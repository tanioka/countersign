#!/usr/bin/env python3
"""試し用の小さな MQTT 3.1.1 ブローカー(sign-pi-kit 用)。127.0.0.1:1883 で 1 本ずつ受ける。
CONNECT → CONNACK、SUBSCRIBE → SUBACK(のあと購読したトピックへ hello を 1 回出す)、PUBLISH(QoS 1 なら PUBACK)、PINGREQ → PINGRESP、DISCONNECT で閉じる。
受けた包みを 1 行ずつ log に書く。使い方: python3 broker.py LOGFILE"""
import socket, sys, threading
log = open(sys.argv[1] if len(sys.argv) > 1 else "broker.log", "w")
def rd(c, n):
    b = b""
    while len(b) < n:
        x = c.recv(n - len(b))
        if not x: raise EOFError
        b += x
    return b
def serve(c):
    try:
        while True:
            h = rd(c, 1)[0]; mul, ln = 1, 0
            while True:
                d = rd(c, 1)[0]; ln += (d & 127) * mul; mul *= 128
                if d < 128: break
            body = rd(c, ln); t = h >> 4
            log.write("%02x %s\n" % (h, body.hex())); log.flush()
            if t == 1: c.sendall(bytes([0x20, 2, 0, 0]))
            elif t == 8:
                c.sendall(bytes([0x90, 3, body[0], body[1], 0]))
                tl = int.from_bytes(body[2:4], "big"); topic = body[4:4 + tl]
                pay = b"hello"; vh = len(topic).to_bytes(2, "big") + topic
                c.sendall(bytes([0x30, len(vh) + len(pay)]) + vh + pay)
            elif t == 3:
                if h & 6:
                    tl = int.from_bytes(body[:2], "big"); c.sendall(bytes([0x40, 2]) + body[2 + tl:4 + tl])
            elif t == 12: c.sendall(bytes([0xD0, 0]))
            elif t == 14: return
    except EOFError: pass
    finally: c.close()
s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s.bind(("127.0.0.1", 1883)); s.listen(5)
while True:
    c, _ = s.accept(); threading.Thread(target=serve, args=(c,), daemon=True).start()
