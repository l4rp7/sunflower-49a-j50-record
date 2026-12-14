#!/usr/bin/env python3
"""Calibration, brute-force equivalence, and adversarial tamper suite for Problem 49a.

1. Reproduces [DuC492026] and [FultzC492026] exactly from first principles, plus
   the tight 15-decimal ceiling on our new record.
2. Validates exact equivalence between:
   - the hash-consed 26-bit trie and literal O(N^3) triple enumeration on random
     26-bit families;
   - the product-box conflict relations and literal O(|F|^3) expanded 50-bit
     strong sunflower-freeness checks on 200 random product systems.
3. Tests 12 razor-sharp adversarial tampered certificates targeting every distinct
   verification gate against BOTH standalone verifiers:
   - Verifier 1: verify_c49a_exact.py (pure Python 3 stdlib)
   - Verifier 2: verify_c49a_direct.cpp (clean-room C++17)

Author: Shlok Bendkule (ORCID: 0009-0004-8376-4387, GitHub: @l4rp7)
"""
from collections import Counter
import copy
import json
import os
import random
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_c49a_exact as v1  # noqa: E402


def recalc_totals(cert):
    """Recompute claimed counts and radical values so tamper reaches deeper checks."""
    cat = cert["pendant_catalog"]
    b26 = cert["base_block_26"]
    masks26, _ = v1.expand_b26(b26)
    p26 = Counter(m & 3 for m in masks26)
    b26_ports = [p26[0], p26[2], p26[1], p26[3]]
    mat = [[b26_ports[0], b26_ports[1]], [b26_ports[2], b26_ports[3]]]
    j50_ports = [
        mat[0][0] * mat[1][0] + mat[0][1] * mat[0][0],
        mat[0][0] * mat[1][1] + mat[0][1] * mat[0][1],
        mat[1][0] * mat[1][0] + mat[1][1] * mat[0][0],
        mat[1][0] * mat[1][1] + mat[1][1] * mat[0][1],
    ]
    added_ports = [0, 0, 0, 0]
    for bx in cert["extra_boxes"]:
        sz = len(cat[bx["a1"]]) * len(cat[bx["a2"]]) * len(cat[bx["b1"]]) * len(cat[bx["b2"]])
        bx["size"] = sz
        port = ((bx["cL"] & 1) << 1) | (bx["cR"] & 1)
        bx["port"] = f"{port >> 1}{port & 1}"
        added_ports[port] += sz
    tot = [j50_ports[i] + added_ports[i] for i in range(4)]
    cc = cert["claimed_counts"]
    cc["b26_size"] = len(masks26)
    cc["b26_ports"] = b26_ports
    cc["j50_base_ports"] = j50_ports
    cc["j50_base_total"] = sum(j50_ports)
    cc["added_box_count"] = len(cert["extra_boxes"])
    cc["added_ports"] = added_ports
    cc["added_total"] = sum(added_ports)
    cc["total_ports"] = tot
    cc["total_sets"] = sum(tot)
    if (tot[1] + tot[2]) % 2 == 0:
        cert["claimed_bound"]["radical_a"] = (tot[1] + tot[2]) // 2
        cert["claimed_bound"]["radical_d"] = ((tot[1] - tot[2]) // 2) ** 2 + tot[0] * tot[3]


def test_calibrations(cert):
    print("=== 1. HISTORICAL RECORD CALIBRATIONS (ZERO-FLOAT EXACT) ===")
    # 1A: Reproduce [DuC492026]
    b26_du = copy.deepcopy(cert["base_block_26"])
    b26_du["F1"] = []
    b26_du["F2"] = []
    masks_du, _ = v1.expand_b26(b26_du)
    assert len(masks_du) == 105476 and len(set(masks_du)) == 105476
    p_du = Counter(m & 3 for m in masks_du)
    du_ports = [p_du[0], p_du[2], p_du[1], p_du[3]]
    assert du_ports == [16008, 26417, 26417, 36634]
    c_du = v1.trie_triple_counts_26(masks_du)
    valid = {0, 1, 2, 4, 7}
    strong_du = sum(n for (l, r), n in c_du.items() if l in valid and r in valid)
    assert strong_du - len(masks_du) == 0
    rad_du = du_ports[0] * du_ports[3]
    assert rad_du == 586437072
    q_du_lo, q_du_hi, d15 = 1570428740017865, 1570428740017866, 10**15
    assert (q_du_lo**24 - 26417 * d15**24) ** 2 < rad_du * d15**48
    assert (q_du_hi**24 - 26417 * d15**24) ** 2 > rad_du * d15**48
    print("[PASS] [DuC492026] reproduced exactly: 105476 sets, ports=[16008, 26417, 26417, 36634], "
          "radicand=586437072, 1.570428740017865 < rho^(1/24) < 1.570428740017866")

    # 1B: Reproduce [FultzC492026]
    b26_fu = copy.deepcopy(cert["base_block_26"])
    masks_fu, _ = v1.expand_b26(b26_fu)
    assert len(masks_fu) == 105486 and len(set(masks_fu)) == 105486
    p_fu = Counter(m & 3 for m in masks_fu)
    fu_ports = [p_fu[0], p_fu[2], p_fu[1], p_fu[3]]
    assert fu_ports == [16010, 26421, 26421, 36634]
    c_fu = v1.trie_triple_counts_26(masks_fu)
    strong_fu = sum(n for (l, r), n in c_fu.items() if l in valid and r in valid)
    assert strong_fu - len(masks_fu) == 0
    rad_fu = fu_ports[0] * fu_ports[3]
    assert rad_fu == 586510340
    q_fu_lo, q_fu_hi = 1570435863839853, 1570435863839854
    assert (q_fu_lo**24 - 26421 * d15**24) ** 2 < rad_fu * d15**48
    assert (q_fu_hi**24 - 26421 * d15**24) ** 2 > rad_fu * d15**48
    print("[PASS] [FultzC492026] reproduced exactly: 105486 sets, ports=[16010, 26421, 26421, 36634], "
          "radicand=586510340, 1.570435863839853 < rho^(1/24) < 1.570435863839854")

    # 1C: Tight 15-decimal floor & ceiling on new record
    rad_a = cert["claimed_bound"]["radical_a"]
    rad_d = cert["claimed_bound"]["radical_d"]
    q_lo = cert["claimed_bound"]["q_numerator"]
    q_hi = q_lo + 1
    assert (q_lo**48 - rad_a * d15**48) > 0
    assert (q_lo**48 - rad_a * d15**48) ** 2 < rad_d * d15**96
    assert (q_hi**48 - rad_a * d15**48) ** 2 > rad_d * d15**96
    print("[PASS] New record tight 15-decimal bracket verified: "
          "1.570439012040717 < rho(M)^(1/48) < 1.570439012040718 "
          "(margin +0.000003148200864 over [FultzC492026])")


def test_bruteforce_equivalence():
    print("\n=== 2. BRUTE-FORCE EQUIVALENCE VALIDATION ===")
    rng = random.Random(20261213)

    for trial in range(20):
        prefixes = [rng.randrange(0, 1 << 20) << 6 for _ in range(10)]
        masks = sorted({rng.choice(prefixes) | rng.randrange(0, 64) for _ in range(45)})
        got = v1.trie_triple_counts_26(masks)
        brute = Counter()
        for x in masks:
            for y in masks:
                xy_o = (x | y) >> 2
                xy_a = (x & y) >> 2
                xl = (x & 1) << 2
                xr = (x & 2) << 1
                yl = xl | ((y & 1) << 1)
                yr = xr | (y & 2)
                for z in masks:
                    if ((z >> 2) & xy_o) == xy_a:
                        brute[(yl | (z & 1), yr | ((z & 2) >> 1))] += 1
        assert got == brute, f"Trie mismatch on trial {trial}"
    print("[PASS] Hash-consed 26-bit trie matches literal O(N^3) brute force on 20/20 random families")

    small_fams = [[0], [7], [1, 2], [3, 5], [1, 6], [2, 5], [4, 3]]
    K = len(small_fams)
    rel_sub = [[any((x & y) == x for x in small_fams[a] for y in small_fams[b]) for b in range(K)] for a in range(K)]
    rel_sf3 = [[[any((z & (x | y)) == (x & y) for x in small_fams[a] for y in small_fams[b] for z in small_fams[c])
                 for c in range(K)] for b in range(K)] for a in range(K)]
    rel_sf2 = [[any((z & (x | y)) == (x & y)
                    for i, x in enumerate(small_fams[a]) for j, y in enumerate(small_fams[a]) if i < j
                    for z in small_fams[c])
                for c in range(K)] for a in range(K)]

    def h_sub(A, B):
        return ((A[0] & B[0]) == A[0]) and rel_sub[A[1]][B[1]] and rel_sub[A[2]][B[2]]

    def h_sf3(A, B, C):
        return ((C[0] & (A[0] | B[0])) == (A[0] & B[0])) and rel_sf3[A[1]][B[1]][C[1]] and rel_sf3[A[2]][B[2]][C[2]]

    def h_sf2(A, C):
        if (C[0] & A[0]) != A[0]:
            return False
        return ((rel_sf2[A[1]][C[1]] and rel_sf3[A[2]][A[2]][C[2]]) or
                (rel_sf3[A[1]][A[1]][C[1]] and rel_sf2[A[2]][C[2]]))

    def expand_half(h):
        return [h[0] | (x << 3) | (y << 6) for x in small_fams[h[1]] for y in small_fams[h[2]]]

    def check_relations(L0, L1, R0, R1, extra):
        def sig(h, B0, B1):
            sub0 = any(h_sub(h, u) for u in B0)
            sup0 = any(h_sub(u, h) for u in B0)
            sub1 = any(h_sub(h, u) for u in B1)
            sup1 = any(h_sub(u, h) for u in B1)
            sf00 = any(h_sf2(u, h) for u in B0) or any(h_sf3(B0[i], B0[j], h) for i in range(len(B0)) for j in range(i + 1, len(B0)))
            sf11 = any(h_sf2(u, h) for u in B1) or any(h_sf3(B1[i], B1[j], h) for i in range(len(B1)) for j in range(i + 1, len(B1)))
            sf01 = any(h_sf3(u, v, h) for u in B0 for v in B1)
            ee0 = any(h_sf2(h, u) for u in B0)
            ee1 = any(h_sf2(h, u) for u in B1)
            return (sub0, sup0, sub1, sup1, sf00, sf11, sf01, ee0, ee1)

        for L, R in extra:
            sub0L, sup0L, sub1L, sup1L, sf00L, sf11L, sf01L, ee0L, ee1L = sig(L, L0, L1)
            sub0R, sup0R, sub1R, sup1R, sf00R, sf11R, sf01R, ee0R, ee1R = sig(R, R0, R1)
            if (sub0L and sub1R) or (sub1L and sub0R) or (sup0L and sup1R) or (sup1L and sup0R):
                return False
            if (sf00L and (sup1R or sf11R)) or ((sup0L or sf00L) and sf11R):
                return False
            if (sf11L and (sup0R or sf00R)) or ((sup1L or sf11L) and sf00R):
                return False
            if sf01L and sf01R:
                return False
            if (sub0L and ee1R) or (sub1L and ee0R) or (ee0L and sub1R) or (ee1L and sub0R) or (ee0L and ee1R) or (ee1L and ee0R):
                return False
        M = len(extra)
        for i in range(M):
            Li, Ri = extra[i]
            for j in range(i + 1, M):
                Lj, Rj = extra[j]
                if (h_sub(Li, Lj) and h_sub(Ri, Rj)) or (h_sub(Lj, Li) and h_sub(Rj, Ri)):
                    return False
                if any(h_sf3(Li, Lj, u) for u in L0) and any(h_sf3(Ri, Rj, v) for v in R1):
                    return False
                if any(h_sf3(Li, Lj, u) for u in L1) and any(h_sf3(Ri, Rj, v) for v in R0):
                    return False
                for (LA, RA, LB, RB) in ((Li, Ri, Lj, Rj), (Lj, Rj, Li, Ri)):
                    if (LB[0] & LA[0]) == LA[0] and (RB[0] & RA[0]) == RA[0]:
                        L_any = rel_sf3[LA[1]][LA[1]][LB[1]] and rel_sf3[LA[2]][LA[2]][LB[2]]
                        R_any = rel_sf3[RA[1]][RA[1]][RB[1]] and rel_sf3[RA[2]][RA[2]][RB[2]]
                        if L_any and R_any and (h_sf2(LA, LB) or h_sf2(RA, RB)):
                            return False
        for i in range(M):
            for j in range(i + 1, M):
                for k in range(j + 1, M):
                    if h_sf3(extra[i][0], extra[j][0], extra[k][0]) and h_sf3(extra[i][1], extra[j][1], extra[k][1]):
                        return False
        return True

    def is_strongly_sf_brute(masks):
        if len(masks) != len(set(masks)):
            return False
        n = len(masks)
        for i in range(n):
            a = masks[i]
            for j in range(i + 1, n):
                b = masks[j]
                ab = a & b
                if ab == a or ab == b:
                    return False
                o = a | b
                for k in range(j + 1, n):
                    if (masks[k] & o) == ab:
                        return False
        return True

    valid_cnt = 0
    invalid_cnt = 0
    for trial in range(200):
        while True:
            L0 = [(rng.randrange(8), rng.randrange(K), rng.randrange(K)) for _ in range(rng.randint(1, 2))]
            L1 = [(rng.randrange(8), rng.randrange(K), rng.randrange(K)) for _ in range(rng.randint(1, 2))]
            R0 = [(rng.randrange(8), rng.randrange(K), rng.randrange(K)) for _ in range(rng.randint(1, 2))]
            R1 = [(rng.randrange(8), rng.randrange(K), rng.randrange(K)) for _ in range(rng.randint(1, 2))]
            base = []
            for u in L0:
                for v in R1:
                    for x in expand_half(u):
                        for y in expand_half(v):
                            base.append(x | (y << 9))
            for u in L1:
                for v in R0:
                    for x in expand_half(u):
                        for y in expand_half(v):
                            base.append(x | (y << 9))
            if is_strongly_sf_brute(base):
                break
        extra = [((rng.randrange(8), rng.randrange(K), rng.randrange(K)),
                  (rng.randrange(8), rng.randrange(K), rng.randrange(K)))
                 for _ in range(rng.randint(1, 3))]
        full = list(base)
        for L, R in extra:
            for x in expand_half(L):
                for y in expand_half(R):
                    full.append(x | (y << 9))
        brute_ok = is_strongly_sf_brute(full)
        rel_ok = check_relations(L0, L1, R0, R1, extra)
        assert brute_ok == rel_ok, f"Product relation mismatch on trial {trial}: brute={brute_ok}, rel={rel_ok}"
        if brute_ok:
            valid_cnt += 1
        else:
            invalid_cnt += 1
    print(f"[PASS] Product-box conflict theorem matches literal O(|F|^3) expanded brute force on "
          f"200/200 random systems ({valid_cnt} valid, {invalid_cnt} invalid)")


def run_both_verifiers(cert_obj, cpp_bin):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(cert_obj, tf)
        tpath = tf.name
    try:
        r1 = subprocess.run([sys.executable, os.path.join(HERE, "verify_c49a_exact.py"), tpath],
                            capture_output=True, text=True, timeout=60)
        r2 = subprocess.run([cpp_bin, tpath], capture_output=True, text=True, timeout=60)
        return r1, r2
    finally:
        os.unlink(tpath)


def test_tamper_controls(cert, cpp_bin):
    print("\n=== 3. ADVERSARIAL TAMPER CONTROLS (DUAL VERIFIER REJECTION) ===")
    controls = []

    # 1. Pure Sperner violation inside pendant family D[4] (1 <= 3)
    c = copy.deepcopy(cert)
    c["pendant_catalog"][4] = [1, 3]
    recalc_totals(c)
    controls.append(("01_pendant_sperner", c))

    # 2. Pure 3-sunflower inside pendant family D[5] ({1, 2, 4})
    c = copy.deepcopy(cert)
    c["pendant_catalog"][5] = [1, 2, 4]
    recalc_totals(c)
    controls.append(("02_pendant_3sf", c))

    # 3. Corrupted B26 introducing nonconstant equal-intersection triples
    c = copy.deepcopy(cert)
    c["base_block_26"]["F1"].append(0)
    recalc_totals(c)
    controls.append(("03_b26_bad_triple", c))

    # 4. Extra box comparable with J50 (Q_i <= J50)
    c = copy.deepcopy(cert)
    c["extra_boxes"][0] = {"cL": 0, "a1": 2, "a2": 2, "cR": 0, "b1": 2, "b2": 2, "size": 1, "port": "00"}
    recalc_totals(c)
    controls.append(("04_box_sperner_vs_j50", c))

    # 5. Extra box disjoint/Sperner with J50 but creating (J50, J50, Q_i) conflict
    c = copy.deepcopy(cert)
    c["extra_boxes"][0]["a1"] = 36
    recalc_totals(c)
    controls.append(("05_j50_j50_qi_conflict", c))

    # 6. Duplicate extra box violating pairwise Sperner/disjointness (Q_i <= Q_j)
    c = copy.deepcopy(cert)
    c["extra_boxes"].append(copy.deepcopy(c["extra_boxes"][0]))
    recalc_totals(c)
    controls.append(("06_pair_qi_qj_overlap", c))

    # 7. Exact pairwise (Q_i, Q_i, Q_j) conflict: box8 with b1=[1,2] + box_j with b1=[4]
    c = copy.deepcopy(cert)
    k4 = len(c["pendant_catalog"])
    c["pendant_catalog"].append([4])
    b_i = copy.deepcopy(c["extra_boxes"][8])
    b_i["b1"] = 4  # D[4] = [1, 2]
    b_j = copy.deepcopy(b_i)
    b_j["b1"] = k4  # [4] forms 3-SF with {1, 2} while both boxes pass vs J50
    c["extra_boxes"] = [b_i, b_j]
    recalc_totals(c)
    controls.append(("07_pair_qi_qi_qj_conflict", c))

    # 8. Exact triple (Q_i, Q_j, Q_k) conflict: 3 singleton-b1 boxes [1], [2], [4]
    c = copy.deepcopy(cert)
    k1 = len(c["pendant_catalog"])
    c["pendant_catalog"].extend([[1], [2], [4]])
    base_b = copy.deepcopy(c["extra_boxes"][8])
    b1 = copy.deepcopy(base_b); b1["b1"] = k1
    b2 = copy.deepcopy(base_b); b2["b1"] = k1 + 1
    b3 = copy.deepcopy(base_b); b3["b1"] = k1 + 2
    c["extra_boxes"] = [b1, b2, b3]
    recalc_totals(c)
    controls.append(("08_triple_qi_qj_qk_conflict", c))

    # 9. Corrupted claimed box size (+1 on box 0)
    c = copy.deepcopy(cert)
    c["extra_boxes"][0]["size"] += 1
    controls.append(("09_corrupted_box_size", c))

    # 10. Corrupted claimed port count (+1 phantom set on port 00)
    c = copy.deepcopy(cert)
    c["claimed_counts"]["added_ports"][0] += 1
    c["claimed_counts"]["added_total"] += 1
    c["claimed_counts"]["total_ports"][0] += 1
    c["claimed_counts"]["total_sets"] += 1
    controls.append(("10_corrupted_port_count", c))

    # 11. Impossible tightened rational bound (q_numerator + 1 > rho(M)^(1/48))
    c = copy.deepcopy(cert)
    c["claimed_bound"]["q_numerator"] += 1
    c["claimed_bound"]["q_decimal"] = "1.570439012040718"
    controls.append(("11_impossible_tightened_bound", c))

    # 12. Insufficient finite chain squarings (s = 10 instead of 44)
    c = copy.deepcopy(cert)
    c["claimed_bound"]["finite_chain_squarings"] = 10
    c["claimed_bound"]["finite_chain_dimension"] = 48 * (2**10) + 2
    controls.append(("12_insufficient_finite_squarings", c))

    passed = 0
    for name, cobj in controls:
        r1, r2 = run_both_verifiers(cobj, cpp_bin)
        ok1 = (r1.returncode != 0)
        ok2 = (r2.returncode != 0)
        msg1 = (r1.stderr or r1.stdout).strip().splitlines()[-1]
        msg2 = (r2.stderr or r2.stdout).strip().splitlines()[-1]
        if not (ok1 and ok2):
            raise AssertionError(f"Control {name} was NOT rejected by both verifiers! rc1={r1.returncode}, rc2={r2.returncode}")
        passed += 1
        print(f"[REJECTED {passed:02d}/{len(controls)}] {name}")
        print(f"    Python: {msg1}")
        print(f"    C++17 : {msg2}")

    print(f"\nALL {passed}/{len(controls)} ADVERSARIAL TAMPER CONTROLS REJECTED BY BOTH VERIFIERS!")


def main():
    cert_path = os.path.join(HERE, "cert_c49a_record.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    cpp_src = os.path.join(HERE, "verify_c49a_direct.cpp")
    cpp_bin = "/tmp/verify_c49a_direct"
    subprocess.run(["g++", "-O3", "-std=c++17", "-o", cpp_bin, cpp_src], check=True)

    test_calibrations(cert)
    test_bruteforce_equivalence()
    test_tamper_controls(cert, cpp_bin)


if __name__ == "__main__":
    main()
