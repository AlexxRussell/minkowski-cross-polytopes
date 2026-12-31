#!/usr/bin/env python3
"""Zero-bare-assert, dual-mode (-B / -B -O) verification of explicit II-16 witnesses."""
from __future__ import annotations

import json
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def fold(mod: int, x: int) -> int:
    r = x % mod
    return r if r <= mod - r else mod - r


def check_cyclic(name: str, mod: int, gen: tuple[int, ...], exp_min: int, exp_ties: int) -> dict:
    require(gen[0] == 1 or any(
        __import__("math").gcd(mod, g) == 1 for g in gen
    ), f"{name}: no unit coordinate")
    vals = [sum(fold(mod, k * a) for a in gen) for k in range(1, mod)]
    mn = min(vals)
    ties = vals.count(mn)
    require(mn == exp_min and ties == exp_ties, f"{name}: got min={mn}, ties={ties}")
    return {"name": name, "order": mod, "min_num": mn, "den": mod, "ties": ties}


def check_binary_plus_odd(
    name: str, p: int, a: tuple[int, ...], masks: tuple[int, ...], exp_min: int, exp_ties: int
) -> dict:
    r = len(masks)
    mod = 2 * p
    vals = []
    for bits in range(1 << r):
        s_vec = [0] * len(a)
        for bi, m in enumerate(masks):
            if (bits >> bi) & 1:
                for j in range(len(a)):
                    if (m >> j) & 1:
                        s_vec[j] ^= 1
        for k in range(p):
            if k == 0 and bits == 0:
                continue
            vals.append(sum(fold(mod, 2 * k * a[j] + p * s_vec[j]) for j in range(len(a))))
    mn = min(vals)
    ties = vals.count(mn)
    order = (1 << r) * p
    require(len(vals) + 1 == order, f"{name}: wrong size")
    require(mn == exp_min and ties == exp_ties, f"{name}: got min={mn}, ties={ties}")
    return {"name": name, "order": order, "min_num": mn, "den": mod, "ties": ties}


def check_rows(name: str, mod: int, rows: list[tuple[int, ...]], exp_order: int, exp_ord2: int, exp_min: int, exp_ties: int) -> dict:
    n = len(rows[0])
    pts = {(0,) * n}
    for row in rows:
        nxt = set()
        for pt in pts:
            q = pt
            while True:
                nxt.add(q)
                q = tuple((q[j] + row[j]) % mod for j in range(n))
                if q == pt:
                    break
        pts = nxt
    require(len(pts) == exp_order, f"{name}: order {len(pts)} != {exp_order}")
    ord2 = sum(all((2 * pt[j]) % mod == 0 for j in range(n)) for pt in pts)
    require(ord2 == exp_ord2, f"{name}: |G[2]| {ord2} != {exp_ord2}")
    vals = [sum(fold(mod, c) for c in pt) for pt in pts if any(pt)]
    mn = min(vals)
    ties = vals.count(mn)
    require(mn == exp_min and ties == exp_ties, f"{name}: got min={mn}, ties={ties}")
    return {"name": name, "order": exp_order, "ord2": ord2, "min_num": mn, "den": mod, "ties": ties}


def main() -> int:
    out = []
    # Dimension 4 ordinary order-18 witness (C_6 x C_3 from ternary tetracode)
    out.append(check_rows("d4_ord_18", 6, [(2, 2, 2, 0), (0, 2, 4, 2), (3, 3, 3, 3)], 18, 2, 6, 16))
    # Dimension 5 ordinary max = 64 (exceeds Case-1 48)
    out.append(check_rows("d5_ord_64", 8, [(0, 1, 1, 2, 4), (1, 0, 4, 2, 1)], 64, 4, 8, 34))
    # Dimension 6 free max = 194, ordinary max = 256 (class 7)
    out.append(check_cyclic("d6_free_194", 194, (1, 35, 61, 75, 81, 91), 196, 12))
    out.append(check_rows("d6_free_160_nonc1", 80, [(0, 0, 40, 40, 40, 0), (1, 5, 6, 14, 28, 31)], 160, 4, 83, 4))
    # All 7 Dimension 6 ordinary order-256 classes + ball-count invariants (Table 3)
    d6_256_specs = [
        ("d6_ord_256_c1", [(0,0,2,6,2,10),(2,2,0,8,2,2),(0,0,0,0,8,8),(0,8,0,8,0,8)], 16, 63, 133),
        ("d6_ord_256_c2", [(0,0,2,6,2,10),(2,2,0,8,2,2),(0,8,0,8,4,12)], 8, 63, 141),
        ("d6_ord_256_c3", [(0,2,2,2,4,6),(2,0,4,2,10,2),(0,0,0,8,0,8),(0,0,8,0,8,8)], 16, 63, 61),
        ("d6_ord_256_c4", [(1,0,11,3,8,9),(0,2,8,2,14,14),(0,0,0,8,0,8)], 8, 47, 117),
        ("d6_ord_256_c5", [(1,0,11,7,8,5),(0,2,8,6,14,10),(0,0,0,8,0,8)], 8, 47, 125),
        ("d6_ord_256_c6", [(0,4,6,3,13,8),(1,2,2,3,5,7)], 4, 54, 109),
        ("d6_ord_256_c7", [(0,4,3,13,10,8),(1,2,3,5,6,7)], 4, 54, 93),
    ]
    for cname, rows, exp_ord2, exp_ties, exp_ball in d6_256_specs:
        rec = check_rows(cname, 16, rows, 256, exp_ord2, 16, exp_ties)
        # Recompute ball-count invariant: folded squares <= 116 (incl. 0)
        pts = {(0,)*6}
        queue = [(0,)*6]
        while queue:
            u = queue.pop()
            for r in rows:
                v = tuple((u[i] + r[i]) % 16 for i in range(6))
                if v not in pts:
                    pts.add(v)
                    queue.append(v)
        ball = sum(1 for pt in pts if sum(fold(16, c)**2 for c in pt) <= 116)
        require(ball == exp_ball, f"{cname}: ball {ball} != {exp_ball}")
        rec["ball_le_116"] = ball
        out.append(rec)
    # Dimension 7 free record 964 (both classes), 958 (3 free + 1 ord), 956, 932, 936, 915, 888
    out.append(check_cyclic("d7_free_964_1", 964, (1, 21, 160, 166, 228, 406, 443), 967, 2))
    out.append(check_cyclic("d7_free_964_2", 964, (1, 41, 106, 176, 293, 432, 446), 966, 2))
    out.append(check_cyclic("d7_free_936_sym", 936, (1, 47, 83, 112, 181, 320, 442), 938, 4))
    out.append(check_cyclic("d7_free_915_prev", 915, (27, 61, 86, 198, 289, 378, 386), 924, 6))
    out.append(check_binary_plus_odd("d7_free_958_m15", 479, (1, 166, 230, 152, 228, 203, 110), (15,), 962, 2))
    out.append(check_binary_plus_odd("d7_free_958_m122", 479, (1, 16, 172, 36, 162, 201, 51), (122,), 959, 2))
    out.append(check_binary_plus_odd("d7_free_958_m55", 479, (1, 190, 230, 211, 199, 205, 157), (55,), 959, 6))
    out.append(check_binary_plus_odd("d7_ord_958_m53", 479, (1, 36, 47, 81, 137, 31, 167), (53,), 958, 4))
    out.append(check_binary_plus_odd("d7_free_956", 239, (1, 4, 34, 90, 12, 102, 41), (62, 70), 482, 2))
    out.append(check_binary_plus_odd("d7_free_932", 233, (1, 9, 40, 115, 34, 95, 97), (46, 87), 470, 2))
    out.append(check_binary_plus_odd("d7_free_888", 111, (1, 38, 90, 79, 84, 17, 55), (15, 52, 67), 223, 2))
    # Dimension 7 rank-3 ordinary 1296
    out.append(
        check_rows(
            "d7_ord_1296",
            36,
            [
                (4, 8, 12, 0, 0, 4, 16),
                (4, 20, 0, 0, 12, 16, 28),
                (4, 20, 24, 12, 0, 16, 16),
                (9, 9, 9, 9, 9, 27, 18),
                (0, 18, 0, 0, 18, 0, 0),
                (0, 0, 18, 0, 0, 18, 0),
            ],
            1296,
            8,
            36,
            55,
        )
    )
    # Dimension 7 rank-4 free 544 (both classes)
    ham_masks = []
    for m in range(128):
        xr = 0
        for i in range(7):
            if (m >> i) & 1:
                xr ^= i + 1
        if xr == 0:
            ham_masks.append(m)
    require(len(ham_masks) == 16, "hamming code size != 16")
    for idx, (a, w, et) in enumerate(
        [
            ((1, 1, 6, 2, 3, 4, 7), (0, 1, 0, 1, 0, 1, 2), 8),
            ((1, 1, 8, 2, 2, 3, 5), (0, 1, 0, 1, 0, 3, 2), 4),
        ],
        1,
    ):
        vals = [
            sum(fold(68, 4 * i * a[j] + 17 * k * w[j] + 34 * ((c >> j) & 1)) for j in range(7))
            for i in range(17)
            for k in range(2)
            for c in ham_masks
            if i or k or c
        ]
        mn = min(vals)
        ties = vals.count(mn)
        require(len(vals) + 1 == 544 and mn == 69 and ties == et, f"544-{idx} mismatch")
        out.append({"name": f"d7_free_544_{idx}", "order": 544, "ord2": 16, "min_num": mn, "den": 68, "ties": ties})
    # Dimension 7 rank-6 ordinary 1536 (simplex)
    pts = set()
    for b0 in range(4):
        for b1 in range(4):
            for b2 in range(4):
                for b3 in range(4):
                    for b4 in range(4):
                        for b5 in range(4):
                            b6 = (-(b0 + b1 + b2 + b3 + b4 + b5)) % 4
                            bs = (b0, b1, b2, b3, b4, b5, b6)
                            xr = 0
                            for j in range(7):
                                if bs[j] & 1:
                                    xr ^= j + 1
                            if xr == 0:
                                for e in range(3):
                                    pts.add(tuple((3 * bs[j] + 4 * e) % 12 for j in range(7)))
    require(len(pts) == 1536, "1536-r6 order != 1536")
    ord2 = sum(all((2 * pt[j]) % 12 == 0 for j in range(7)) for pt in pts)
    vals = [sum(fold(12, c) for c in pt) for pt in pts if any(pt)]
    mn = min(vals)
    ties = vals.count(mn)
    require(ord2 == 64 and mn == 12 and ties == 119, "1536-r6 mismatch")
    out.append({"name": "d7_ord_1536_r6", "order": 1536, "ord2": ord2, "min_num": mn, "den": 12, "ties": ties})
    # Negative control: corrupt witness minimum must be rejected
    neg_rejected = False
    try:
        check_cyclic("neg_ctrl", 964, (1, 21, 160, 166, 228, 406, 443), 968, 2)
    except RuntimeError:
        neg_rejected = True
    require(neg_rejected, "negative control was not rejected")
    print(json.dumps({"status": "PASS", "checked_witnesses": len(out), "negative_control_rejected": neg_rejected, "witnesses": out}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
