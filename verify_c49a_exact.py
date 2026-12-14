#!/usr/bin/env python3
"""Standalone pure-Python 3 exact integer verifier for Problem 49a (C_49).

Standard library only. Zero floating-point arithmetic.
Verifies from first principles that the 50-point augmented two-block join
B50 = (B26 join B26) U (Union_{i=0}^{31} Q_i) is strongly sunflower-free
(no nonconstant triple A, B, C with A & B = A & C = B & C, allowing repeats),
computes its exact port counts, checks the exact algebraic radical bound, and
executes a directed-rounding integer matrix-squaring proof on a finite chain.

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: @l4rp7)
"""
from collections import Counter
from itertools import product
import json
import os
import sys
import time


def fail(msg):
    raise ValueError(f"VERIFICATION FAILED: {msg}")


def check_eq(label, got, expected):
    if got != expected:
        fail(f"{label}: got {got}, expected {expected}")
    print(f"[PASS] {label}: {got}")


def expand_b26(b26):
    """Expand the 26-bit integer masks of the base block B26."""
    X = b26["X"]
    E1 = b26["E1"]
    E2 = b26["E2"]
    F1 = b26["F1"]
    F2 = b26["F2"]
    H = b26["H"]

    def pack(c, h1, h2):
        return c | (h1 << 6) | (h2 << 16)

    slots = [[m >> 1 for m in H if (m & 1) != b] for b in (0, 1)]
    masks = []
    for x in X:
        for a, b in product(slots[x & 1], slots[(x >> 1) & 1]):
            masks.append(pack(x >> 2, a, b))
    for x in E1:
        for b in slots[(x >> 1) & 1]:
            masks.append(pack(x >> 2, 0, b))
    for x in E2:
        for a in slots[x & 1]:
            masks.append(pack(x >> 2, a, 0))
    for c in F1:
        masks.append(pack(c, 1023, 0))
    for c in F2:
        masks.append(pack(c, 0, 1023))
    return masks, slots


def trie_triple_counts_26(masks):
    """Exact 5-branch trie enumeration of equal-intersection triples off ports 0,1.

    Operates directly on all expanded 26-bit integer masks without assuming any
    host/pendant structure. Interns identical bit-subtrees losslessly (hash-consed
    binary trie / BDD) and memoizes exact (left, right) port-pattern count tables.
    """
    bit_order = tuple(range(2, 26))
    root = [None, None]
    for m in masks:
        node = root
        for b in bit_order[:-1]:
            bit = (m >> b) & 1
            nxt = node[bit]
            if nxt is None:
                nxt = [None, None]
                node[bit] = nxt
            node = nxt
        last_bit = (m >> bit_order[-1]) & 1
        leaf = node[last_bit]
        if leaf is None:
            leaf = []
            node[last_bit] = leaf
        leaf.append(m & 3)

    intern_map = {}
    children = []
    leaves = []

    def intern(node, depth):
        if node is None:
            return -1
        if depth == 24:
            key = (24, tuple(sorted(node)))
            nid = intern_map.get(key)
            if nid is None:
                nid = len(children)
                intern_map[key] = nid
                children.append(None)
                leaves.append(key[1])
            return nid
        c0 = intern(node[0], depth + 1)
        c1 = intern(node[1], depth + 1)
        key = (depth, c0, c1)
        nid = intern_map.get(key)
        if nid is None:
            nid = len(children)
            intern_map[key] = nid
            children.append((c0, c1))
            leaves.append(None)
        return nid

    root_id = intern(root, 0)

    # Precompute permutation lookup on 6-bit (left<<3)|right keys for S_3
    perm_orders = (
        (0, 1, 2),
        (0, 2, 1),
        (1, 0, 2),
        (1, 2, 0),
        (2, 0, 1),
        (2, 1, 0),
    )
    perm_idx_map = []
    for od in perm_orders:
        tbl = [0] * 64
        for k in range(64):
            l = k >> 3
            r = k & 7
            lb = ((l >> 2) & 1, (l >> 1) & 1, l & 1)
            rb = ((r >> 2) & 1, (r >> 1) & 1, r & 1)
            nl = (lb[od[0]] << 2) | (lb[od[1]] << 1) | lb[od[2]]
            nr = (rb[od[0]] << 2) | (rb[od[1]] << 1) | rb[od[2]]
            tbl[k] = (nl << 3) | nr
        perm_idx_map.append(tbl)

    # Map sorting order of (u, v, w) to the permutation that restores (u, v, w)
    # If sorted tuple is (s0, s1, s2) = (t[p0], t[p1], t[p2]), then t[i] is at inv[i] in sorted.
    def canonicalize(u, v, w):
        if u <= v:
            if v <= w:
                return (u, v, w), 0  # (0,1,2) -> inv (0,1,2)
            if u <= w:
                return (u, w, v), 1  # sorted=(u,w,v), orig=(s0,s2,s1)
            return (w, u, v), 3      # sorted=(w,u,v), orig=(s1,s2,s0)
        else:
            if u <= w:
                return (v, u, w), 2  # sorted=(v,u,w), orig=(s1,s0,s2)
            if v <= w:
                return (v, w, u), 4  # sorted=(v,w,u), orig=(s2,s0,s1)
            return (w, v, u), 5      # sorted=(w,v,u), orig=(s2,s1,s0)

    memo = {}

    def solve(u, v, w):
        key, p_id = canonicalize(u, v, w)
        res = memo.get(key)
        if res is None:
            su, sv, sw = key
            ch_u = children[su]
            if ch_u is None:
                d = {}
                for x in leaves[su]:
                    xl = (x & 1) << 2
                    xr = (x & 2) << 1
                    for y in leaves[sv]:
                        yl = xl | ((y & 1) << 1)
                        yr = xr | (y & 2)
                        for z in leaves[sw]:
                            kk = ((yl | (z & 1)) << 3) | (yr | ((z & 2) >> 1))
                            d[kk] = d.get(kk, 0) + 1
                res = tuple(d.items())
            else:
                u0, u1 = ch_u
                v0, v1 = children[sv]
                w0, w1 = children[sw]
                d = {}
                for a, b, c in ((u0, v0, w0), (u1, v0, w0), (u0, v1, w0), (u0, v0, w1), (u1, v1, w1)):
                    if a >= 0 and b >= 0 and c >= 0:
                        for kk, cnt in solve(a, b, c):
                            d[kk] = d.get(kk, 0) + cnt
                res = tuple(d.items())
            memo[key] = res
        if p_id == 0 or not res:
            return res
        tbl = perm_idx_map[p_id]
        return tuple((tbl[kk], cnt) for kk, cnt in res)

    raw = solve(root_id, root_id, root_id)
    counts = Counter()
    for kk, cnt in raw:
        counts[(kk >> 3, kk & 7)] += cnt
    return counts


def strip_bit(c, del_bit):
    return ((c & 1) | ((c >> 2) << 1)) if del_bit == 1 else (c >> 1)


def verify_strongly_sperner_3sf_10bit(fam, idx):
    """Exhaustively verify a 10-bit pendant family is strongly sunflower-free."""
    if not isinstance(fam, list) or len(fam) == 0:
        fail(f"Pendant family D[{idx}] must be a non-empty list")
    seen = set()
    for x in fam:
        if not isinstance(x, int) or isinstance(x, bool) or not (0 <= x < 1024):
            fail(f"Pendant family D[{idx}] contains invalid 10-bit mask {x}")
        if x in seen:
            fail(f"Pendant family D[{idx}] contains duplicate mask {x}")
        seen.add(x)
    n = len(fam)
    for i in range(n):
        a = fam[i]
        for j in range(i + 1, n):
            b = fam[j]
            ab = a & b
            if ab == a or ab == b:
                fail(f"Pendant family D[{idx}] violates Sperner: {a}, {b}")
            o = a | b
            for k in range(j + 1, n):
                if (fam[k] & o) == ab:
                    fail(f"Pendant family D[{idx}] contains 3-sunflower: {a}, {b}, {fam[k]}")


def verify_certificate(cert_path):
    t0 = time.monotonic()
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    b26 = cert["base_block_26"]
    catalog = cert["pendant_catalog"]
    boxes = cert["extra_boxes"]
    claimed_counts = cert["claimed_counts"]
    claimed_bound = cert["claimed_bound"]

    # ------------------------------------------------------------------
    # STEP 1: Verify 26-point base block B26 and its 2-copy join J50
    # ------------------------------------------------------------------
    masks26, slots = expand_b26(b26)
    check_eq("B26 generated masks", len(masks26), claimed_counts["b26_size"])
    uniq26 = {m for m in masks26 if isinstance(m, int) and 0 <= m < (1 << 26)}
    check_eq("B26 distinct 26-bit masks", len(uniq26), claimed_counts["b26_size"])

    ports26 = Counter(m & 3 for m in masks26)
    b26_ports = [ports26[0], ports26[2], ports26[1], ports26[3]]  # 00, 01, 10, 11
    check_eq("B26 port counts (00,01,10,11)", b26_ports, claimed_counts["b26_ports"])

    counts26 = trie_triple_counts_26(masks26)
    valid_pat = {0, 1, 2, 4, 7}
    strong26 = sum(n for (l, r), n in counts26.items() if l in valid_pat and r in valid_pat)
    check_eq("B26 nonconstant equal-intersection triples", strong26 - len(masks26), 0)

    # Confirm 2-copy join J50 = B26 join B26 has 0 nonconstant glued triples
    ends, starts = Counter(), Counter()
    for (l, r), n in counts26.items():
        if l in valid_pat:
            ends[r] += n
        if r in valid_pat:
            starts[l] += n
    joined = sum(ends[t] * starts[7 ^ t] for t in range(8))
    mat26 = [[b26_ports[0], b26_ports[1]], [b26_ports[2], b26_ports[3]]]
    j50_base_ports = [
        mat26[0][0] * mat26[1][0] + mat26[0][1] * mat26[0][0],  # 00
        mat26[0][0] * mat26[1][1] + mat26[0][1] * mat26[0][1],  # 01
        mat26[1][0] * mat26[1][0] + mat26[1][1] * mat26[0][0],  # 10
        mat26[1][0] * mat26[1][1] + mat26[1][1] * mat26[0][1],  # 11
    ]
    j50_base_total = sum(j50_base_ports)
    check_eq("J50 base port counts (00,01,10,11)", j50_base_ports, claimed_counts["j50_base_ports"])
    check_eq("J50 base compatible pairs", j50_base_total, claimed_counts["j50_base_total"])
    check_eq("J50 base nonconstant glued triples", joined - j50_base_total, 0)

    # ------------------------------------------------------------------
    # STEP 2: Verify pendant catalog D[0..K-1]
    # ------------------------------------------------------------------
    K = len(catalog)
    if K < 4:
        fail("Pendant catalog must contain at least the 4 base families D[0..3]")
    check_eq("Catalog D[0] == PF[0]", sorted(catalog[0]), sorted(slots[0]))
    check_eq("Catalog D[1] == PF[1]", sorted(catalog[1]), sorted(slots[1]))
    check_eq("Catalog D[2] == [0]", sorted(catalog[2]), [0])
    check_eq("Catalog D[3] == [1023]", sorted(catalog[3]), [1023])
    for k in range(K):
        verify_strongly_sperner_3sf_10bit(catalog[k], k)
    print(f"[PASS] All {K} pendant families verified distinct 10-bit strongly sunflower-free")

    # ------------------------------------------------------------------
    # STEP 3: Precompute exact relation tables on D[0..K-1]
    # ------------------------------------------------------------------
    rel_sub = [[False] * K for _ in range(K)]
    for a in range(K):
        Da = catalog[a]
        for b in range(K):
            Db = catalog[b]
            hit = False
            for x in Da:
                for y in Db:
                    if (x & y) == x:
                        hit = True
                        break
                if hit:
                    break
            rel_sub[a][b] = hit

    rel_sf3 = [[[False] * K for _ in range(K)] for _ in range(K)]
    rel_sf2same = [[False] * K for _ in range(K)]
    for a in range(K):
        Da = catalog[a]
        for b in range(a, K):
            Db = catalog[b]
            pairs_any = set()
            pairs_diff = set()
            if a == b:
                for i, x in enumerate(Da):
                    pairs_any.add((x, x))
                    for j in range(i + 1, len(Da)):
                        y = Da[j]
                        oa = (x | y, x & y)
                        pairs_any.add(oa)
                        pairs_diff.add(oa)
            else:
                for x in Da:
                    for y in Db:
                        pairs_any.add((x | y, x & y))
            for c in range(K):
                Dc = catalog[c]
                hit = False
                for o, an in pairs_any:
                    for z in Dc:
                        if (z & o) == an:
                            hit = True
                            break
                    if hit:
                        break
                rel_sf3[a][b][c] = hit
                rel_sf3[b][a][c] = hit
                if a == b:
                    hit_d = False
                    for o, an in pairs_diff:
                        for z in Dc:
                            if (z & o) == an:
                                hit_d = True
                                break
                        if hit_d:
                            break
                    rel_sf2same[a][c] = hit_d
    print(f"[PASS] Precomputed exact subset & 3-SF relation tables on K={K} pendant families")

    # ------------------------------------------------------------------
    # STEP 4: Build base half-boxes L0, L1, R0, R1 and cross-check sizes
    # ------------------------------------------------------------------
    b26_boxes = []
    for x in b26["X"]:
        b26_boxes.append((x >> 2, x & 1, (x >> 1) & 1))
    for x in b26["E1"]:
        b26_boxes.append((x >> 2, 2, (x >> 1) & 1))
    for x in b26["E2"]:
        b26_boxes.append((x >> 2, x & 1, 2))
    for c in b26["F1"]:
        b26_boxes.append((c, 3, 2))
    for c in b26["F2"]:
        b26_boxes.append((c, 2, 3))

    L0, L1, R0, R1 = [], [], [], []
    for c, t1, t2 in b26_boxes:
        if ((c >> 1) & 1) == 0:
            L0.append((strip_bit(c, 1), t1, t2))
        else:
            L1.append((strip_bit(c, 1), t1, t2))
        if (c & 1) == 0:
            R0.append((strip_bit(c, 0), t1, t2))
        else:
            R1.append((strip_bit(c, 0), t1, t2))

    box_sum_L0 = sum(len(catalog[t1]) * len(catalog[t2]) for _, t1, t2 in L0)
    box_sum_L1 = sum(len(catalog[t1]) * len(catalog[t2]) for _, t1, t2 in L1)
    box_sum_R0 = sum(len(catalog[t1]) * len(catalog[t2]) for _, t1, t2 in R0)
    box_sum_R1 = sum(len(catalog[t1]) * len(catalog[t2]) for _, t1, t2 in R1)
    check_eq("Box decomposition J50 size check",
             box_sum_L0 * box_sum_R1 + box_sum_L1 * box_sum_R0, j50_base_total)

    def half_sub(A, B):
        return ((A[0] & B[0]) == A[0]) and rel_sub[A[1]][B[1]] and rel_sub[A[2]][B[2]]

    def triple_half_hit(e1, e2, b, same_box):
        if (b[0] & (e1[0] | e2[0])) != (e1[0] & e2[0]):
            return False
        if not same_box:
            return rel_sf3[e1[1]][e2[1]][b[1]] and rel_sf3[e1[2]][e2[2]][b[2]]
        return ((rel_sf2same[e1[1]][b[1]] and rel_sf3[e1[2]][e1[2]][b[2]]) or
                (rel_sf3[e1[1]][e1[1]][b[1]] and rel_sf2same[e1[2]][b[2]]))

    def triple_base2_extra(b1, b2, e, same_base):
        if (e[0] & (b1[0] | b2[0])) != (b1[0] & b2[0]):
            return False
        if not same_base:
            return rel_sf3[b1[1]][b2[1]][e[1]] and rel_sf3[b1[2]][b2[2]][e[2]]
        return ((rel_sf2same[b1[1]][e[1]] and rel_sf3[b1[2]][b1[2]][e[2]]) or
                (rel_sf3[b1[1]][b1[1]][e[1]] and rel_sf2same[b1[2]][e[2]]))

    def half_sig_vs_base(h, B0, B1):
        sub0 = sup0 = sub1 = sup1 = sf00 = sf11 = sf01 = ee0 = ee1 = False
        for i, u in enumerate(B0):
            if half_sub(h, u):
                sub0 = True
            if half_sub(u, h):
                sup0 = True
            if not sf00 and triple_base2_extra(u, u, h, True):
                sf00 = True
            if not ee0 and triple_half_hit(h, h, u, True):
                ee0 = True
            if not sf00:
                for j in range(i + 1, len(B0)):
                    if triple_base2_extra(u, B0[j], h, False):
                        sf00 = True
                        break
        for i, u in enumerate(B1):
            if half_sub(h, u):
                sub1 = True
            if half_sub(u, h):
                sup1 = True
            if not sf11 and triple_base2_extra(u, u, h, True):
                sf11 = True
            if not ee1 and triple_half_hit(h, h, u, True):
                ee1 = True
            if not sf11:
                for j in range(i + 1, len(B1)):
                    if triple_base2_extra(u, B1[j], h, False):
                        sf11 = True
                        break
        for u in B0:
            if sf01:
                break
            for v in B1:
                if triple_base2_extra(u, v, h, False):
                    sf01 = True
                    break
        return (sub0, sup0, sub1, sup1, sf00, sf11, sf01, ee0, ee1)

    def pair_hits_base(A, B, Base):
        for u in Base:
            if triple_half_hit(A, B, u, False):
                return True
        return False

    def two_same_one_other(LA, RA, LB, RB):
        if (LB[0] & LA[0]) != LA[0] or (RB[0] & RA[0]) != RA[0]:
            return False
        L_any = rel_sf3[LA[1]][LA[1]][LB[1]] and rel_sf3[LA[2]][LA[2]][LB[2]]
        R_any = rel_sf3[RA[1]][RA[1]][RB[1]] and rel_sf3[RA[2]][RA[2]][RB[2]]
        if not (L_any and R_any):
            return False
        L_diff = ((rel_sf2same[LA[1]][LB[1]] and rel_sf3[LA[2]][LA[2]][LB[2]]) or
                  (rel_sf3[LA[1]][LA[1]][LB[1]] and rel_sf2same[LA[2]][LB[2]]))
        R_diff = ((rel_sf2same[RA[1]][RB[1]] and rel_sf3[RA[2]][RA[2]][RB[2]]) or
                  (rel_sf3[RA[1]][RA[1]][RB[1]] and rel_sf2same[RA[2]][RB[2]]))
        return L_diff or R_diff

    # ------------------------------------------------------------------
    # STEP 5: Verify EVERY extra box Q_i against J50, pairs, and triples
    # ------------------------------------------------------------------
    M = len(boxes)
    check_eq("Extra box count", M, claimed_counts["added_box_count"])
    parsed_boxes = []
    added_ports = [0, 0, 0, 0]

    for idx, bx in enumerate(boxes):
        cL, a1, a2 = bx["cL"], bx["a1"], bx["a2"]
        cR, b1, b2 = bx["cR"], bx["b1"], bx["b2"]
        for nm, val, lim in [("cL", cL, 32), ("cR", cR, 32),
                             ("a1", a1, K), ("a2", a2, K), ("b1", b1, K), ("b2", b2, K)]:
            if not isinstance(val, int) or isinstance(val, bool) or not (0 <= val < lim):
                fail(f"Box {idx} field {nm}={val} out of range [0, {lim})")
        sz = len(catalog[a1]) * len(catalog[a2]) * len(catalog[b1]) * len(catalog[b2])
        if sz != bx["size"]:
            fail(f"Box {idx} size mismatch: computed {sz}, claimed {bx['size']}")
        port = ((cL & 1) << 1) | (cR & 1)
        if bx.get("port") != f"{port >> 1}{port & 1}":
            fail(f"Box {idx} port mismatch: computed {port>>1}{port&1}, claimed {bx.get('port')}")
        added_ports[port] += sz
        L = (cL, a1, a2)
        R = (cR, b1, b2)
        parsed_boxes.append((L, R, sz))

        sub0L, sup0L, sub1L, sup1L, sf00L, sf11L, sf01L, ee0L, ee1L = half_sig_vs_base(L, L0, L1)
        sub0R, sup0R, sub1R, sup1R, sf00R, sf11R, sf01R, ee0R, ee1R = half_sig_vs_base(R, R0, R1)
        if (sub0L and sub1R) or (sub1L and sub0R):
            fail(f"Box {idx} violates Sperner/disjointness (Q_i <= J50)")
        if (sup0L and sup1R) or (sup1L and sup0R):
            fail(f"Box {idx} violates Sperner/disjointness (J50 <= Q_i)")
        if (sf00L and (sup1R or sf11R)) or ((sup0L or sf00L) and sf11R):
            fail(f"Box {idx} creates (J50, J50, Q_i) conflict on branch L0 x R1")
        if (sf11L and (sup0R or sf00R)) or ((sup1L or sf11L) and sf00R):
            fail(f"Box {idx} creates (J50, J50, Q_i) conflict on branch L1 x R0")
        if sf01L and sf01R:
            fail(f"Box {idx} creates cross-branch (J50, J50, Q_i) conflict")
        if (sub0L and ee1R) or (sub1L and ee0R) or (ee0L and sub1R) or (ee1L and sub0R) or (ee0L and ee1R) or (ee1L and ee0R):
            fail(f"Box {idx} creates self-(J50, Q_i, Q_i) conflict")

    print(f"[PASS] All {M} boxes verified disjoint/Sperner with J50, (J50,J50,Q_i)=0, (J50,Q_i,Q_i)=0")

    pair_checks = 0
    for i in range(M):
        Li, Ri, _ = parsed_boxes[i]
        for j in range(i + 1, M):
            Lj, Rj, _ = parsed_boxes[j]
            pair_checks += 1
            if half_sub(Li, Lj) and half_sub(Ri, Rj):
                fail(f"Boxes ({i}, {j}) violate Sperner/disjointness (Q_i <= Q_j)")
            if half_sub(Lj, Li) and half_sub(Rj, Ri):
                fail(f"Boxes ({i}, {j}) violate Sperner/disjointness (Q_j <= Q_i)")
            if pair_hits_base(Li, Lj, L0) and pair_hits_base(Ri, Rj, R1):
                fail(f"Boxes ({i}, {j}) create (J50, Q_i, Q_j) conflict on L0 x R1")
            if pair_hits_base(Li, Lj, L1) and pair_hits_base(Ri, Rj, R0):
                fail(f"Boxes ({i}, {j}) create (J50, Q_i, Q_j) conflict on L1 x R0")
            if two_same_one_other(Li, Ri, Lj, Rj):
                fail(f"Boxes ({i}, {j}) create (Q_i, Q_i, Q_j) conflict")
            if two_same_one_other(Lj, Rj, Li, Ri):
                fail(f"Boxes ({i}, {j}) create (Q_j, Q_j, Q_i) conflict")
    print(f"[PASS] All {pair_checks} box pairs verified Sperner/disjoint, (J50,Q_i,Q_j)=0, (Q_i,Q_i,Q_j)=0")

    triple_checks = 0
    for i in range(M):
        Li, Ri, _ = parsed_boxes[i]
        for j in range(i + 1, M):
            Lj, Rj, _ = parsed_boxes[j]
            oL = Li[0] | Lj[0]
            aL = Li[0] & Lj[0]
            oR = Ri[0] | Rj[0]
            aR = Ri[0] & Rj[0]
            for k in range(j + 1, M):
                Lk, Rk, _ = parsed_boxes[k]
                triple_checks += 1
                if (Lk[0] & oL) != aL or (Rk[0] & oR) != aR:
                    continue
                if (rel_sf3[Li[1]][Lj[1]][Lk[1]] and rel_sf3[Li[2]][Lj[2]][Lk[2]] and
                        rel_sf3[Ri[1]][Rj[1]][Rk[1]] and rel_sf3[Ri[2]][Rj[2]][Rk[2]]):
                    fail(f"Boxes ({i}, {j}, {k}) create (Q_i, Q_j, Q_k) 3-sunflower conflict")
    print(f"[PASS] All {triple_checks} distinct box triples verified (Q_i,Q_j,Q_k)=0")

    # ------------------------------------------------------------------
    # STEP 6: Exact port counts, radical inequality, and finite chain check
    # ------------------------------------------------------------------
    check_eq("Added port counts (00,01,10,11)", added_ports, claimed_counts["added_ports"])
    check_eq("Added total sets", sum(added_ports), claimed_counts["added_total"])
    total_ports = [j50_base_ports[i] + added_ports[i] for i in range(4)]
    check_eq("B50 total port counts (00,01,10,11)", total_ports, claimed_counts["total_ports"])
    check_eq("B50 total sets", sum(total_ports), claimed_counts["total_sets"])

    N00, N01, N10, N11 = total_ports
    if (N01 + N10) % 2 != 0 or (N01 - N10) % 2 != 0:
        fail("Expected N01 + N10 and N01 - N10 to be even for integer radical form")
    rad_a = (N01 + N10) // 2
    rad_d = ((N01 - N10) // 2) ** 2 + N00 * N11
    check_eq("Radical integer part a = (N01+N10)/2", rad_a, claimed_bound["radical_a"])
    check_eq("Radicand d = ((N01-N10)/2)^2 + N00*N11", rad_d, claimed_bound["radical_d"])

    p = claimed_bound["q_numerator"]
    d = claimed_bound["q_denominator"]
    if not (isinstance(p, int) and isinstance(d, int) and p > 0 and d > 0):
        fail("Invalid rational q = p/d")
    check_eq("Strictly exceeds FultzC492026 (1.570435863839853)",
             p * 10**15 > 1570435863839853 * d, True)
    lhs = p**48 - rad_a * (d**48)
    check_eq("Exact algebraic inequality q^48 < a + sqrt(d)",
             lhs > 0 and lhs * lhs < rad_d * (d**96), True)

    scale_exp = claimed_bound["finite_chain_scale_exp"]
    squarings = claimed_bound["finite_chain_squarings"]
    scale = 10**scale_exp
    a = (N01 * scale * (d**48)) // (p**48)
    b = (N00 * scale * (d**48)) // (p**48)
    c = (N11 * scale * (d**48)) // (p**48)
    e = (N10 * scale * (d**48)) // (p**48)
    for _ in range(squarings):
        a, b, c, e = (
            (a * a + b * c) // scale,
            (b * (a + e)) // scale,
            (c * (a + e)) // scale,
            (b * c + e * e) // scale,
        )
    dim = 48 * (2**squarings) + 2
    check_eq("Finite chain dimension 48*2^s + 2", dim, claimed_bound["finite_chain_dimension"])
    check_eq("Finite chain size > (109/100) * q^n",
             100 * (a + b + c + e) * (d**2) > 109 * scale * (p**2), True)

    elapsed = time.monotonic() - t0
    print(f"ALL CHECKS PASSED IN {elapsed:.3f}s! Certified C_49 > {claimed_bound['q_decimal']}")


if __name__ == "__main__":
    default_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_c49a_record.json")
    path = sys.argv[1] if len(sys.argv) > 1 else default_path
    verify_certificate(path)
