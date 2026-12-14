# Erdős–Szemerédi 3-Sunflower-Free Capacity ($C_{49}$, Problem `49a`) — Verification Bundle

- **Author:** Shlok Bendkule (ORCID: `0009-0004-8376-4387`, GitHub: `@l4rp7`)
- **Date:** 2026-12-14
- **Problem:** Terence Tao's Optimization Problems — `49a` (`C_49`, Erdős–Szemerédi 3-sunflower-free capacity)
- **Live Record Beaten:** `[FultzC492026]` (`> 1.570435863839853*`, 13 Dec 2026)
- **New Certified Bound:** **`C_49 > 1.570439012040717*`** (exact rational `1570439012040717 / 10^15`)
- **Exact Algebraic Rate:** $(1{,}284{,}666{,}131 + \sqrt{1{,}638{,}109{,}385{,}613{,}247{,}764})^{1/48} = 1.5704390120407178922031382\ldots$
- **Margin over `[FultzC492026]`:** **`+0.000003148200864`** (`+3.148200864e-06`)

## Construction Summary

Starting from the 26-point strongly sunflower-free base block $B_{26}$ of `[FultzC492026]` ($105{,}486$ sets, port counts $(16010, 26421, 26421, 36634)$), we form the opposite-port two-block join $J_{50} = B_{26} \bowtie B_{26}$ ($5{,}350{,}973{,}410$ compatible pairs on $50$ points, port counts $(846000420, 1284579581, 1284579581, 1935813828)$) and adjoin $32$ pairwise disjoint product boxes
$$
Q_i = \{c_{L,i}\} \times D[a_{1,i}] \times D[a_{2,i}] \times \{c_{R,i}\} \times D[b_{1,i}] \times D[b_{2,i}] \qquad (0 \le i < 32)
$$
over a catalog $D[0\ldots 36]$ of $37$ strongly sunflower-free 10-bit pendant families ($D[0] = \mathrm{PF}[0]$ of size $75$, $D[1] = \mathrm{PF}[1]$ of size $46$, $D[2] = \{0\}$, $D[3] = \{1023\}$, and $33$ auxiliary families of sizes $1, 2, 12, 26$).

- **Added sets:** $+525{,}292$ with port counts $(102856, 89700, 83400, 249336)$ in order $(00, 01, 10, 11)$.
- **Total 50-point block $B_{50}$:** $5{,}351{,}498{,}702$ sets with port counts $(N_{00}, N_{01}, N_{10}, N_{11}) = (846103276, 1284669281, 1284662981, 1936063164)$.
- **Transfer matrix ($48$ new points per chained copy):**
  $$
  M = N J = \begin{pmatrix} 1284669281 & 846103276 \\ 1936063164 & 1284662981 \end{pmatrix}, \qquad \rho(M) = 1284666131 + \sqrt{1638109385613247764}.
  $$
- **Finite chain certificate:** With $q = 1570439012040717 / 10^{15}$ and scale $S = 10^{80}$, $44$ downward-rounded integer matrix squarings prove that the chained family on $n = 48 \cdot 2^{44} + 2 = 844{,}424{,}930{,}131{,}970$ points contains strictly more than $(109/100)\,q^n$ sets; tensor powers of this single finite strongly sunflower-free family certify $C_{49} > q$ unconditionally by the DEGKM opposite-port gluing lemma (`[DEGKM1997]`, Lemma 4.4).

## Files in This Repository

1. `cert_c49a_record.json` — Complete self-contained integer certificate (base block $B_{26}$, all $37$ pendant families $D[0\ldots 36]$, all $32$ product boxes $Q_0\ldots Q_{31}$, exact port counts, radical parameters, and finite squaring parameters).
2. `verify_c49a_exact.py` — **Verifier 1**: Standalone pure-Python 3 stdlib exact integer verifier (zero floats, hash-consed 26-bit literal trie + complete product conflict checks + arbitrary-precision algebraic and finite-chain verification).
3. `verify_c49a_direct.cpp` — **Verifier 2**: Independently written zero-shared-code C++17 exact integer verifier (zero external libs, zero floats, non-memoized direct flat-array 26-bit trie + explicit per-bit weight $\neq 2$ checks + self-contained base-$10^9$ `BigUInt` engine).
4. `run_tamper_controls_c49a.py` — Calibration, brute-force equivalence, and adversarial negative-control suite:
   - Exact zero-float reproduction of `[DuC492026]` and `[FultzC492026]`, plus the tight 15-decimal ceiling on our new record.
   - Literal $O(N^3)$ brute-force equivalence tests on 20 random 26-bit trie instances and 200 random product-box systems.
   - 12 adversarial tampered certificates targeting every distinct verification gate, verified rejected by **both** Verifier 1 and Verifier 2 (`12/12` rejected).
5. `LICENSE` — MIT License.
6. `SHA256SUMS.txt` — Cryptographic SHA-256 checksums for all repository files.

## Quick Verification Commands

```bash
# 1. Verify SHA-256 integrity
sha256sum -c SHA256SUMS.txt

# 2. Run Verifier 1 (pure Python 3 stdlib, zero floats)
python3 verify_c49a_exact.py cert_c49a_record.json

# 3. Compile and run Verifier 2 (clean-room C++17, zero floats)
g++ -O3 -std=c++17 -Wall -Wextra -o /tmp/verify_c49a_direct verify_c49a_direct.cpp
/tmp/verify_c49a_direct cert_c49a_record.json

# 4. Run historical calibrations, brute-force equivalence, and 12 dual-verifier tamper controls
python3 run_tamper_controls_c49a.py
```

## AI-Assistance Disclosure

Directed, audited, and verified by Shlok Bendkule (`@l4rp7`, ORCID `0009-0004-8376-4387`) with AI research assistance (Google Gemini) for combinatorial search over the 50-point two-block join, dual zero-float verifier implementation, negative-control testing, and writeup preparation.
