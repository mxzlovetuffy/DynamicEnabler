#!/usr/bin/env python3
"""
island_transparent.py — DynamicEnabler 灵动岛「透明胶囊」增强

功能：
  1. 把灵动岛胶囊的黑色底色变成透明（保留内容、图标）。
  2. 保留一条 2.5 pt 的边缘描边，颜色随系统状态切换：
       - 正在录屏（屏幕录制）：蓝色边线（只有边缘线是蓝色，内部透明）
       - 未录屏：灰黑色边线
  3. 每 0.02 s 修一次（SwiftUI 状态切换会重建图层），并对与主脚本注入的
     DynamicEnablerTopHit / DynamicEnablerTopStrip 黑层做同样处理。
  4. 默认同时隐藏胶囊内的毛玻璃背景层（CABackdropLayer），--keep-glass 可保留。

原理速记（为什么之前会整片变蓝）：
  系统在黑色胶囊后面藏了一个 2.5 pt 大一圈的「蓝色胶囊」图层（圆角 21），
  录屏时它露出的 2.5 pt 就是蓝边。把黑底清掉后，这层蓝色整块露出来 → 整片蓝。
  所以这里把该图层从「填充」改成「只画 2.5 pt 边框」（backgroundColor=clear,
  borderWidth=2.5, borderColor=…），内部保持透明。

录屏状态判断：
  由本脚本启动的后台小助手（--watch）每 0.4 s 检查是否有录屏进程在跑，
  通过 Darwin 通知 local.dynamic.island.transparent.rec 把状态告诉注入的 runtime。

限制：
  - 纯内存注入，重启 MenuBarAgent / 重启系统后失效，需要重新运行本脚本。
  - 透明后没有不透明形状供 WindowServer 做点击命中测试，顶边整条可点的效果会减弱。
  - 录屏检测按进程名匹配（screencapture / Screenshot / OBS / CleanShot X 等常见录屏程序），
    未覆盖的录屏软件可能仍显示灰黑边。

用法：
  python3 island_transparent.py            # 透明底 + 黑灰/蓝边（自动随录屏切换）
  python3 island_transparent.py --keep-glass

注意：同一次登录内只需运行一次。重复运行会在同一进程里重新编译表达式（旧的
注入代码可能被卸载），如要重来，请先重启 MenuBarAgent / 注销再运行。
"""

import argparse
import ctypes
import importlib.util
import json
import os
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ENABLE = os.path.join(HERE, "enable_dynamic_island.py")

NOTIFY_NAME = b"local.dynamic.island.transparent.rec"
SUPPORT_DIR = os.path.expanduser("~/Library/Application Support/DynamicEnabler")
WATCH_PIDFILE = os.path.join(SUPPORT_DIR, "island_transparent_watch.pid")

# Processes whose presence means "screen recording is active".
RECORDING_PROCESS_NAMES = [
    "screencapture",
    "Screenshot",
    "OBS",
    "obs",
    "CleanShot X",
    "ScreenFlow",
    "ScreenFloat",
    "Capto",
    "Screenium",
    "Movavi",
    "Apeaksoft",
]

EXTRA_DECLS = r'''
extern "C" {
CGFloat CGColorGetAlpha(CGColorRef);
unsigned long CGColorGetNumberOfComponents(CGColorRef);
const CGFloat *CGColorGetComponents(CGColorRef);
CGColorRef CGColorCreateSRGB(CGFloat, CGFloat, CGFloat, CGFloat);
char *strstr(const char *, const char *);
NSString *NSStringFromClass(Class);
SEL sel_registerName(const char *);
Class objc_getClass(const char *);
int vsnprintf(char *, unsigned long, const char *, __builtin_va_list);
int notify_register_check(const char *, int *);
int notify_get_state(int, unsigned long long *);
void objc_setAssociatedObject(id, const void *, id, unsigned long);
BOOL class_replaceMethod(Class, SEL, IMP, const char *);
id objc_getAssociatedObject(id, const void *);
}
@interface NSString (DET)
- (const char *)UTF8String;
@end
@interface CALayer (DET)
@property BOOL hidden;
@property float opacity;
@property BOOL masksToBounds;
@property CGFloat borderWidth;
@property CGColorRef borderColor;
@end
'''

SOURCE = r'''
static char de_buf[4096];
static unsigned long de_len;
static void de_printf(const char *fmt, ...) {
    if (de_len + 512 > sizeof(de_buf)) return;
    __builtin_va_list ap; __builtin_va_start(ap, fmt);
    int n = vsnprintf(de_buf + de_len, sizeof(de_buf) - de_len, fmt, ap);
    __builtin_va_end(ap);
    if (n > 0) de_len += (unsigned long)n;
}

static Class deT_class;
static int deT_cleared, deT_windows, deT_hideBackdrop = 1;
static int deT_notifyTok = 0;
static BOOL deT_notifyReady = NO;
static BOOL deT_rec = NO;
static IMP deT_origSetBG = 0;
static IMP deT_origSetHidden = 0;
static char deT_haloKey;
static CGColorRef deT_greyCol = 0;
static CGColorRef deT_blueCol = 0;
static unsigned long deT_ticks = 0;
static unsigned long deT_blackSeen = 0;

static Class deT_classOf(id o) { return ((Class (*)(id, SEL))(void *)objc_msgSend)(o, sel_registerName("class")); }
static const char *deT_cstr(id s) { return s ? ((const char *(*)(id, SEL))(void *)objc_msgSend)(s, NSSelectorFromString(@"UTF8String")) : ""; }
static CGColorRef deT_clearColor(void) { return CGColorGetConstantColor(*(CFStringRef *)dlsym((void *)-2, "kCGColorClear")); }
static BOOL deT_boolOf(id o) { return ((BOOL (*)(id, SEL))(void *)objc_msgSend)(o, sel_registerName("boolValue")); }

static CGColorRef deT_grey(void) {
    if (!deT_greyCol) deT_greyCol = CGColorCreateSRGB(0.15, 0.15, 0.16, 0.95);
    return deT_greyCol;
}
static CGColorRef deT_blue(void) {
    if (!deT_blueCol) deT_blueCol = CGColorCreateSRGB(0.00, 0.46, 0.93, 1.00);
    return deT_blueCol;
}

static BOOL deT_isNearBlack(CGColorRef c) {
    if (!c) return NO;
    if (CGColorGetAlpha(c) < 0.85) return NO;
    unsigned long k = CGColorGetNumberOfComponents(c);
    const CGFloat *cc = CGColorGetComponents(c);
    if (k >= 4) return (cc[0] <= 0.06 && cc[1] <= 0.06 && cc[2] <= 0.06);
    if (k == 2) return (cc[0] <= 0.06);
    return NO;
}

static BOOL deT_isBlue(CGColorRef c) {
    if (!c) return NO;
    if (CGColorGetAlpha(c) < 0.3) return NO;
    unsigned long k = CGColorGetNumberOfComponents(c);
    const CGFloat *cc = CGColorGetComponents(c);
    if (k < 4) return NO;
    return (cc[2] > 0.5 && cc[0] < 0.25 && cc[1] > 0.2 && cc[1] < 0.85);
}

static BOOL deT_isRim(CALayer *l) {
    if (l.cornerRadius < 12.0) return NO;
    if (l.borderWidth <= 2.0) return NO;
    if (l.backgroundColor) return NO;
    return l.frame.size.width >= 100.0;
}

static BOOL deT_blackCapsule(CALayer *l) {
    if (!deT_isNearBlack(l.backgroundColor)) return NO;
    return l.cornerRadius >= 12.0;
}

static BOOL deT_coloredCapsule(CALayer *l) {
    CGColorRef c = l.backgroundColor;
    if (!c) return NO;
    if (CGColorGetAlpha(c) < 0.3) return NO;
    if (l.cornerRadius < 12.0) return NO;
    unsigned long k = CGColorGetNumberOfComponents(c);
    const CGFloat *cc = CGColorGetComponents(c);
    if (k >= 4) {
        CGFloat mx = cc[0]; if (cc[1] > mx) mx = cc[1]; if (cc[2] > mx) mx = cc[2];
        if (mx < 0.12) return NO;
    } else if (k == 2) {
        if (cc[0] < 0.12) return NO;
    }
    return YES;
}

// Turn a coloured capsule (the blue recording halo / hover halo) into a 2.5 pt border.
// NOTE: does not touch backgroundColor (caller sets it, so the swizzled setter is not re-entered).
static void deT_applyHalo(CALayer *l, CGColorRef c) {
    BOOL blue = deT_isBlue(c);
    id flag = ((id (*)(id, SEL, BOOL))(void *)objc_msgSend)((id)objc_getClass("NSNumber"), sel_registerName("numberWithBool:"), blue);
    objc_setAssociatedObject(l, &deT_haloKey, flag, 1); // retain
    l.borderWidth = 2.5;
    if (blue) {
        l.borderColor = deT_rec ? deT_blue() : deT_grey();
        l.opacity = 1.0f; // keep the rim visible regardless of the system's idle fade
    } else {
        l.borderColor = c; // hover halo keeps its own (grey) colour
    }
}

// ---- instant hooks so SwiftUI re-renders don't flash black --------------------
static void deT_swzSetBG(id self, SEL _cmd, CGColorRef c) {
    CALayer *l = (CALayer *)self;
    CGColorRef out = c;
    if (c) {
        id flag = objc_getAssociatedObject(l, &deT_haloKey);
        if (!flag && deT_coloredCapsule(l)) {
            deT_applyHalo(l, c);
            out = deT_clearColor();
        } else if (deT_isNearBlack(c) && l.cornerRadius >= 12.0 && l.masksToBounds) {
            out = deT_clearColor();
        }
    }
    ((void (*)(id, SEL, CGColorRef))(void *)deT_origSetBG)(self, _cmd, out);
}

static void deT_swzSetHidden(id self, SEL _cmd, BOOL h) {
    if (!h && deT_hideBackdrop) {
        const char *cn = deT_cstr((id)NSStringFromClass(deT_classOf(self)));
        if (strstr(cn, "BackdropLayer")) h = YES;
    }
    ((void (*)(id, SEL, BOOL))(void *)deT_origSetHidden)(self, _cmd, h);
}

static void deT_walk(CALayer *l, int *count) {
    if (!l || *count > 700) return;
    (*count)++;
    CGColorRef clear = deT_clearColor();
    NSString *nm = l.name;
    const char *nms = nm ? deT_cstr((id)nm) : "";
    BOOL isDE = strstr(nms, "DynamicEnabler") != 0;
    const char *cn = deT_cstr((id)NSStringFromClass(deT_classOf((id)l)));
    id flag = objc_getAssociatedObject(l, &deT_haloKey);
    if (deT_hideBackdrop && strstr(cn, "BackdropLayer")) {
        if (!l.hidden) { l.hidden = YES; deT_cleared++; }
    } else if (!flag && (isDE || deT_blackCapsule(l))) {
        if (l.backgroundColor) {
            if (deT_isNearBlack(l.backgroundColor)) deT_blackSeen++;
            l.backgroundColor = clear;
            deT_cleared++;
        }
    } else if (flag || deT_isRim(l)) {
        BOOL blueHalo = flag ? deT_boolOf(flag) : YES;
        if (blueHalo) {
            l.borderWidth = 2.5;
            l.borderColor = deT_rec ? deT_blue() : deT_grey();
            if (l.opacity != 1.0f) l.opacity = 1.0f;
        } else if (flag) {
            if (l.opacity != 0.0f && l.borderWidth > 2.0) {} // hover halo: untouched
        }
        if (l.backgroundColor) { l.backgroundColor = clear; deT_cleared++; }
    } else if (deT_coloredCapsule(l)) {
        deT_applyHalo(l, l.backgroundColor);
        l.backgroundColor = clear;
        deT_cleared++;
    }
    id sub = ((id (*)(id, SEL))(void *)objc_msgSend)((id)l, NSSelectorFromString(@"sublayers"));
    if (sub) {
        unsigned long n = ((unsigned long (*)(id, SEL))(void *)objc_msgSend)(sub, sel_registerName("count"));
        for (unsigned long i = 0; i < n; i++) {
            id c = ((id (*)(id, SEL, unsigned long))(void *)objc_msgSend)(sub, sel_registerName("objectAtIndex:"), i);
            deT_walk((CALayer *)c, count);
        }
    }
}

static void deT_scan(void) {
    deT_ticks++;
    deT_cleared = 0; deT_windows = 0;
    if (deT_notifyReady) {
        unsigned long long st = 0;
        if (notify_get_state(deT_notifyTok, &st) == 0) deT_rec = (st != 0);
    }
    [CATransaction begin];
    [CATransaction setDisableActions:YES];
    NSArray *wins = [NSApp windows];
    unsigned long wn = wins ? ((unsigned long (*)(id, SEL))(void *)objc_msgSend)((id)wins, sel_registerName("count")) : 0;
    for (unsigned long i = 0; i < wn; i++) {
        NSWindow *w = (NSWindow *)((id (*)(id, SEL, unsigned long))(void *)objc_msgSend)((id)wins, sel_registerName("objectAtIndex:"), i);
        if (w.level != 26 || w.frame.size.height < 200) continue;
        deT_windows++;
        NSView *root = w.contentView.superview ?: w.contentView;
        if (!root) continue;
        int c = 0;
        deT_walk(root.layer, &c);
    }
    [CATransaction commit];
}

static void deT_tick(id self, SEL cmd, id timer) { deT_scan(); }

const char *island_transparent_install_str(int hideBackdrop) {
    de_len = 0;
    deT_hideBackdrop = hideBackdrop;
    if (notify_register_check((const char *)"local.dynamic.island.transparent.rec", &deT_notifyTok) == 0) deT_notifyReady = YES;
    if (!deT_origSetBG) {
        Method m = class_getInstanceMethod((Class)objc_getClass("CALayer"), NSSelectorFromString(@"setBackgroundColor:"));
        if (m) deT_origSetBG = method_setImplementation(m, (IMP)deT_swzSetBG);
    }
    if (!deT_origSetHidden) {
        Method m = class_getInstanceMethod((Class)objc_getClass("CALayer"), NSSelectorFromString(@"setHidden:"));
        if (m) deT_origSetHidden = method_setImplementation(m, (IMP)deT_swzSetHidden);
    }
    Class existing = objc_getClass("DynamicEnablerTransparentRuntime3");
    if (existing) {
        // Already injected earlier in this process: take over its timer by replacing tick:.
        class_replaceMethod(existing, NSSelectorFromString(@"tick:"), (IMP)deT_tick, "v@:@");
        deT_class = existing;
        deT_scan();
        de_printf("OK adopted existing runtime ticks=%lu rec=%d\n", deT_ticks, (int)deT_rec);
        return de_buf;
    }
    if (!existing) {
        Class c = objc_allocateClassPair([NSObject class], "DynamicEnablerTransparentRuntime3", 0);
        if (!c) { de_printf("ERR could not create runtime class\\n"); return de_buf; }
        if (!class_addMethod(c, NSSelectorFromString(@"tick:"), (IMP)deT_tick, "v@:@")) {
            objc_disposeClassPair(c);
            de_printf("ERR could not add tick: method\\n");
            return de_buf;
        }
        objc_registerClassPair(c);
        deT_class = c;
        id inst = [[c alloc] init];
        NSTimer *t = [NSTimer timerWithTimeInterval:0.02 target:inst selector:NSSelectorFromString(@"tick:") userInfo:nil repeats:YES];
        t.tolerance = 0.005;
        [NSRunLoop.mainRunLoop addTimer:t forMode:NSRunLoopCommonModes];
    } else {
        deT_class = existing;
    }
    deT_scan();
    de_printf("OK installed hideBackdrop=%d ticks=%lu blackSeen=%lu rec=%d\\n", deT_hideBackdrop, deT_ticks, deT_blackSeen, (int)deT_rec);
    return de_buf;
}

const char *island_transparent_stats_str(void) {
    de_len = 0;
    de_printf("STATS ticks=%lu blackSeen=%lu rec=%d hideBackdrop=%d\\n", deT_ticks, deT_blackSeen, (int)deT_rec, deT_hideBackdrop);
    return de_buf;
}
'''

LLDB_LOADER = r'''
import json
import lldb

__SOURCE_PATH__ = None
__HIDE_BACKDROP__ = 0
__EXPR__ = "install"


def __lldb_init_module(debugger, unused):
    target = debugger.GetSelectedTarget()
    process = target.GetProcess()
    result = {"ok": False}
    try:
        if not process.IsValid() or process.GetState() != lldb.eStateStopped:
            raise RuntimeError("MenuBarAgent did not stop for the debugger")
        main = next((t for t in process if t.GetQueueName() == "com.apple.main-thread"), None)
        if main is None:
            main = next((t for t in process if t.GetIndexID() == 1), None)
        if main is None:
            raise RuntimeError("MenuBarAgent's main thread could not be found")
        process.SetSelectedThread(main)
        options = lldb.SBExpressionOptions()
        options.SetLanguage(lldb.eLanguageTypeObjC_plus_plus)
        options.SetTimeoutInMicroSeconds(8000000)
        options.SetTryAllThreads(False)
        options.SetIgnoreBreakpoints(True)
        options.SetUnwindOnError(True)
        with open(__SOURCE_PATH__) as f:
            options.SetPrefix(f.read())
        if __EXPR__ == "install":
            expr = "(const char *)island_transparent_install_str(%d)" % __HIDE_BACKDROP__
        else:
            expr = "(const char *)island_transparent_stats_str()"
        v = target.EvaluateExpression(expr, options)
        err = v.GetError()
        if err.Fail():
            raise RuntimeError(str(err)[:1500])
        e2 = lldb.SBError()
        text = process.ReadCStringFromMemory(v.GetValueAsUnsigned(), 65536, e2)
        if e2.Fail():
            raise RuntimeError("could not read install result: " + str(e2))
        result = {"ok": text.startswith("OK") or text.startswith("STATS"), "report": text.strip()}
    except Exception as error:
        result = {"ok": False, "error": str(error)}
    finally:
        if process.IsValid() and process.GetState() == lldb.eStateStopped:
            process.Detach()
        print("ISLAND_TRANSPARENT " + json.dumps(result), flush=True)
'''


def load_prefix():
    spec = importlib.util.spec_from_file_location("enable_dynamic_island", ENABLE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.TOP_HIT_JIT_PREFIX


# ---------------------------------------------------------------- watcher side

def _notify_lib():
    return ctypes.CDLL(None)


def recording_now():
    for name in RECORDING_PROCESS_NAMES:
        r = subprocess.run(["pgrep", "-x", name], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if r.returncode == 0:
            return True
    return False


def watch_loop():
    lib = _notify_lib()
    lib.notify_register_check.argtypes = [ctypes.c_char_p, ctypes.POINTER(ctypes.c_int)]
    lib.notify_register_check.restype = ctypes.c_uint32
    lib.notify_set_state.argtypes = [ctypes.c_int, ctypes.c_uint64]
    lib.notify_set_state.restype = ctypes.c_uint32
    lib.notify_post.argtypes = [ctypes.c_char_p]
    lib.notify_post.restype = ctypes.c_uint32
    tok = ctypes.c_int(0)
    if lib.notify_register_check(NOTIFY_NAME, ctypes.byref(tok)) != 0:
        return 1
    last = None
    while True:
        try:
            rec = recording_now()
            if last is None or rec != last:
                lib.notify_set_state(tok, 1 if rec else 0)
                lib.notify_post(NOTIFY_NAME)
                last = rec
        except Exception:
            pass
        time.sleep(0.3)


def stop_watcher():
    try:
        with open(WATCH_PIDFILE) as f:
            pid = int(f.read().strip())
        os.kill(pid, signal.SIGTERM)
    except Exception:
        pass
    try:
        os.remove(WATCH_PIDFILE)
    except OSError:
        pass


def spawn_watcher():
    stop_watcher()
    try:
        os.makedirs(SUPPORT_DIR, exist_ok=True)
    except OSError:
        pass
    p = subprocess.Popen([sys.executable, os.path.abspath(__file__), "--watch"],
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                         start_new_session=True, close_fds=True)
    try:
        with open(WATCH_PIDFILE, "w") as f:
            f.write(str(p.pid))
    except OSError:
        pass


# ---------------------------------------------------------------- lldb side

def run_lldb(expr_mode, hide_backdrop=True):
    pid = subprocess.run(["pgrep", "-x", "MenuBarAgent"], text=True, stdout=subprocess.PIPE).stdout.strip().splitlines()
    if not pid:
        return {"ok": False, "error": "MenuBarAgent is not running"}
    pid = int(pid[0])

    source = "#define DYNAMIC_ENABLER_JIT 1\n" + load_prefix() + "\n" + EXTRA_DECLS + "\n" + SOURCE
    workdir = tempfile.mkdtemp(prefix="island_transparent_")
    src_path = os.path.join(workdir, "Transparent.mm")
    loader_path = os.path.join(workdir, "load_transparent.py")
    with open(src_path, "w") as f:
        f.write(source)
    loader = (LLDB_LOADER.replace("__SOURCE_PATH__ = None", "__SOURCE_PATH__ = " + repr(src_path))
              .replace("__HIDE_BACKDROP__ = 0", "__HIDE_BACKDROP__ = " + str(0 if hide_backdrop is False else (1 if hide_backdrop is True else 1)))
              .replace('__EXPR__ = "install"', '__EXPR__ = ' + repr(expr_mode)))
    with open(loader_path, "w") as f:
        f.write(loader)

    checked = subprocess.run(["xcrun", "clang", "-fsyntax-only", "-arch", "arm64e", "-fno-objc-arc", src_path],
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    if checked.returncode:
        return {"ok": False, "error": "compile check failed:\n" + checked.stdout[-2000:]}

    loaded = subprocess.run(["xcrun", "lldb", "--batch", "-o", "process attach --pid %d" % pid,
                             "-o", "command script import " + json.dumps(loader_path)],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    records = [line.partition("ISLAND_TRANSPARENT ")[2] for line in loaded.stdout.splitlines()
               if line.startswith("ISLAND_TRANSPARENT ")]
    if not records:
        return {"ok": False, "error": "lldb did not return a result:\n" + loaded.stdout[-1500:]}
    return json.loads(records[-1])


def main():
    parser = argparse.ArgumentParser(description="Make the DynamicEnabler Dynamic Island capsule transparent.")
    parser.add_argument("--keep-glass", action="store_true", help="keep the island's backdrop blur layer")
    parser.add_argument("--watch", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--stop-watch", action="store_true", help="stop the recording-state helper")
    args = parser.parse_args()

    if args.watch:
        return watch_loop()
    if args.stop_watch:
        stop_watcher()
        print("已停止录屏状态助手。")
        return 0

    result = run_lldb("install", hide_backdrop=True if not args.keep_glass else False)
    if result.get("ok"):
        spawn_watcher()
        print("灵动岛已设为透明底（本次登录有效，重启后需重新运行）。" + result.get("report", ""))
        print("边框：未录屏=黑灰色，录屏中=蓝色细边；内部透明。")
        print("恢复黑底：重启 MenuBarAgent 后重新运行 enable_dynamic_island.py，或注销/重启。")
        return 0
    print("失败：" + result.get("error", "unknown"))
    return 1


if __name__ == "__main__":
    sys.exit(main())
