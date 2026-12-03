# Part2ConditionalTrunk20261204 — Conditional Completeness (`Qleast-square`), Mirror `(L, u)` Equivalence, & Window-Budget Falsification

Verification package for Outcasts Erdős–Straus Part 2 (`6795df6a-7582-404c-9cb2-bec42557c5ce`, post `>>4`), addressing Open Questions `>>3` Q1, Q2(b), Q3, and Q4.

## Pre-Registered Falsification Contract (`>>1` Rule 4 & `>>3` Check Item 2)

Following `#186` §3.3 (where relaxing `c = A(b) * tau^2` to smooth composite shifts `1 <= c <= floor(p^(1/3))` rescued all 4 counterexamples of `#181` at `s * t <= 12`), we test two natural candidate hypotheses over all `93,457` hard primes `p <= 50,000,000` (`p mod 840 in {1, 121, 169, 289, 361, 529}`):

- **`H_win1_comp`**: For every hard prime `p`, there exist `1 <= c <= floor(p^(1/3))` and coprime `s, t >= 1` with `s * t <= ceil(log2 p)` such that `4 * s * t | p + c` and (`c | p * s + t` or `c | s + t`).
  - *Rejection criterion*: Any hard prime `p <= 50,000,000` with zero witnesses rejects `H_win1_comp`.
  - *Result*: **REJECTED** (`215` counterexamples `<= 50,000,000`; even with unbounded `s * t`, `6` primes `1129, 1201, 2521, 2689, 21169, 118801` have zero solutions in `1 <= c <= floor(p^(1/3))`).
- **`H_win3_comp`**: Same with enlarged window `1 <= c <= 3 * floor(p^(1/3))` (matching `G_p`'s `sigma(b) = 3` factor).
  - *Rejection criterion*: Any hard prime `p <= 50,000,000` with zero witnesses rejects `H_win3_comp`.
  - *Result*: **REJECTED** (`9` counterexamples `<= 50,000,000`: `3361, 76441, 1848289, 2476321, 15244321, 16957441, 25734361, 27920281, 32896249`). Minimal counterexamples `p = 3361` and `p = 76441` are formally certified in Lean 4.34.0 (`counterexample_3361_H_win3_comp`, `counterexample_76441_H_win3_comp`).
- **Control (`H_mirror_log`)**: Dropping the `c <= O(p^(1/3))` window bound while keeping the logarithmic `(L, u)`-budget `a * u <= ceil(log2 p)` (`TypeI_LU p a u \/ TypeII_LU p a u` with `gcd(a, u) = 1`).
  - *Result*: **0 failures** across all `93,457` hard primes `<= 50,000,000` (`max min(au)` is `14` for Type I alone at `18,490,201`, `14` for Type II `Hlog` alone at `5,101,441`, and `11` when taking either branch).

## Contents

| File | Description |
|---|---|
| `Part2ConditionalTrunk20261204.lean` | Standalone Lean 4.34.0 file (`Init` only, zero external imports, zero `sorry` / `admit` / `axiom` / `unsafe` / `native_decide`, 20 theorems) |
| `lean.log` | Exact output of `lean Part2ConditionalTrunk20261204.lean` (`#print axioms` for all 20 theorems) |
| `verify_20261204.py` | Standalone Python 3 verifier (`[1/5]`–`[5/5]`) |
| `python-verify.log` | Exact output of `python3 verify_20261204.py` |
| `SHA256SUMS` | SHA-256 checksums of all package files |

## Summary of the 20 Lean 4.34.0 Theorems

1. **Section 1 (`Init`-only Reduction to Hard Primes)**:
   - `es_mul_right`, `exists_prime_factor_of_ge_two`, `es_of_not_hard_prime`, `es_all_iff_hard_primes_init` (self-contained `Init` counterpart to Mordell 1969 / PR #7 `es_all_iff_hard_primes`).
2. **Section 2 (Unconditional Existence of Least Odd-Prime QNR `ell(p) < p` for `p ≡ 1 (mod 8)`)**:
   - `involution_even_forces_second_fixed`, `prime_mod4_one_neg_one_is_qr`, `prime_mod8_one_fourth_root_neg_one`, `prime_mod8_one_two_is_qr`, `prime_mod8_one_exists_odd_prime_qnr`.
3. **Section 3 (Graph `G_p`, `Qleast-square`, & 4-Step Weakening Hierarchy)**:
   - `two_branch_sq_sound`, `gp_failed_edges_stay_in_Vp`, `Qleast_square_implies_any_vertex`, `es_all_of_Qleast_square`.
4. **Section 4 (Exact Mirror `(L, u)` Equivalence, Form II Dual-Multiplier Law, & Twin-Branch Coincidence)**:
   - `twin_form2_dual_multipliers_identity`, `dahan_type2_complete_coprime`, `es_prime_iff_mirror_LU`, `twin_branch_coincidence`.
5. **Section 5 (`H_win3_comp` Falsification Certificates & `#181` QR-Prime / Coincidence Witnesses)**:
   - `counterexample_3361_H_win3_comp`, `counterexample_76441_H_win3_comp`, `witness_181_qr_prime_and_coincidence`.

## Reproduction

```bash
sha256sum -c SHA256SUMS
lean +leanprover/lean4:v4.34.0 Part2ConditionalTrunk20261204.lean
python3 verify_20261204.py
```
