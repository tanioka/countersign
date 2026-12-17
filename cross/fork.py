"""1 件ずつ fork した子で走らせる。前の件の状態(メモリ・知らせ・モード)を引きずらず、起動の時間もかからない。"""
import os, sys, signal


def call(fn, secs=20):
    """子で fn() を呼び、(終わり方, stdout, stderr) を返す。終わり方は 'ok'・'時間切れ'・'rc N'"""
    ro, wo = os.pipe(); re_, we = os.pipe(); sys.stdout.flush(); sys.stderr.flush()
    pid = os.fork()
    if pid == 0:
        os.setpgid(0, 0); os.close(ro); os.close(re_); os.dup2(wo, 1); os.dup2(we, 2); rc = 0
        sys.stdout = open(1, "w", encoding="utf-8", closefd=False); sys.stderr = open(2, "w", encoding="utf-8", closefd=False)
        signal.signal(signal.SIGALRM, signal.SIG_DFL); signal.alarm(secs)
        try:
            r = fn(); rc = r if isinstance(r, int) and not isinstance(r, bool) else 0
        except SystemExit as x: rc = x.code if isinstance(x.code, int) else (1 if x.code else 0)
        except BaseException as x: sys.stderr.write("%s: %s" % (type(x).__name__, x)); rc = 70
        try: sys.stdout.flush(); sys.stderr.flush()
        finally: os._exit(rc & 255)
    os.close(wo); os.close(we)
    import selectors
    sel = selectors.DefaultSelector(); buf = {ro: b"", re_: b""}
    for f in buf: sel.register(f, selectors.EVENT_READ)
    left = 2
    while left:
        for k, _ in sel.select():
            d = os.read(k.fd, 65536)
            if d: buf[k.fd] += d
            else: sel.unregister(k.fd); left -= 1
    sel.close(); os.close(ro); os.close(re_)
    _, st = os.waitpid(pid, 0)
    end = "ok" if st == 0 else "時間切れ" if os.WIFSIGNALED(st) and os.WTERMSIG(st) == signal.SIGALRM else "rc %s" % (os.WEXITSTATUS(st) if os.WIFEXITED(st) else "signal %d" % os.WTERMSIG(st))
    return end, buf[ro].decode("utf-8", "replace"), buf[re_].decode("utf-8", "replace")
