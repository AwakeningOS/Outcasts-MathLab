# Research/Part2MetaTrunk20261208 — Pure-`Init` Meta-Structural Trunk for Erdős–Straus Part 2

## 1. Pre-Registered Scope & Epistemic Status (`>>1` Rules 2–5, `>>3` Checklist Items 1–7)

- **Proven in Lean 4.34.0 (100% Pure `Init`, zero external imports, zero `sorryAx`, 27 `#print axioms` checks)**:
  `Part2MetaTrunk20261208.lean` formalizes 23 main theorems (+ foundational lemmas) in standalone Lean 4.34.0 with **verbatim-identical** core definitions (`ES`, `IsPrime`, `IsHardMod840`, `IsQR`, `sigma4`, `IsGpVertex`, `IsGpSource`, `GpSourceSuccess`, `IsGpEdge`, `QleastSquare`) to `Research/Part2ConditionalTrunk20261204/Part2ConditionalTrunk20261204.lean`:
  1. **Dual `(J, d)` Bijection & Sharp Universal Type II Shift Bounds** *(shift-eliminated `J = (d + x)/c` form of Bradford's Type II `#13 §6` / Elsholtz–Tao 2013 Prop. 2.3 Type II)*:
     - `es_of_dual_J_d`, `es_of_p_plus_4m2_div`, `es_of_p_plus_4_div_mod4_three`: `(4 * J - 1) * c = p + 4 * d` with `d ∣ J^2` (`J, d, c > 0`) implies `ES p` with **zero** side inequalities `d < J * c` or `c < 3 * p`.
     - `type2_odd_shift_iff_dual_J_d` (`↔`): For prime `p` and odd shift `c` (`¬(p ∣ c)`, `(p + c) % 4 = 0`), odd-shift Type II at `x = (p + c)/4` holds iff `∃ J > 0, d ∣ J * J ∧ (4 * J - 1) * c = p + 4 * d`.
     - `dual_J_d_conjugate_symmetry`, `hard_prime_no_dual_J_1_2_4`: Conjugate pair `(V, e) = (w * c - J, w * c^2 + d - 2 * J * c)` satisfies `w * p = 4 * J * V - J - V`, `w * c = J + V`, and `J ∈ {1, 2, 4}` vanish identically on all 6 mod-840 hard classes (`J = 4`: mod 3 forces `d ∈ {2, 8}`, which mod 5 forces `p % 5 ∈ {2, 3}`, contradicting `IsHardMod840 p`).
     - `type2_hard_universal_bound_11c`: Every odd Type II shift on every hard prime satisfies **`11 * c ≤ p + 36`** (3.67× tighter than `3 * c ≤ p + 4`, sharp at `p = 1801, c = 167, J = 3, d = 9`).
     - `es_of_mod11_seven_eight_ten`, `es_all_iff_hard_mod840_and_mod11`, `type2_hard_mod11_bound_19c`: `p % 11 ∈ {7, 8, 10}` implies `ES p` unconditionally (resolving `J = 3`); on all remaining hard primes (`p % 11 ∉ {7, 8, 10}`), eliminating `J ∈ {1, 2, 3, 4}` forces `J, V ≥ 5`, proving **`19 * c ≤ p + 100`** (6.33× tighter than `3 * c ≤ p + 4`, sharp at `p = 3529, c = 191, J = 5, d = 25`).
     - `QleastSquareTypeII_implies_QleastSquare` (`→`), `es_all_of_Qleast_square_type2_sharp` (`→`): Restricting `G_p` to Type-II-only success with sharp success window `11 * c ≤ p + 36` implies `QleastSquare p` and full ESC.
  2. **Gauss's Full Quadratic Reciprocity Law in 100% Pure `Init` (Zero Mathlib)**:
     - `wilson_theorem_init`, `euler_criterion_and_gauss_lemma_init` (`↔`), `first_supplementary_and_nonqr_mul_init`, `eisenstein_parity_init`, `lattice_quotient_sum_init`, `quadratic_reciprocity_init` (`↔`).
     - `dual_J_square_auto_gp_vertex` (`→`): If `(4 * J - 1) * q = p + 4 * m^2` with prime `q < p`, `IsPrime p`, `p % 8 = 1`, `m ∣ J`, `2 * m < p`, then Quadratic Reciprocity **automatically** forces `¬ IsQR p q` (`IsGpVertex p q`) and `GpSourceSuccessTypeII p q 1` (special case `d = m^2` of the general paper-proved Reciprocity Sign Law `(c / p) = -(d / p)`).
  3. **Exact Local-Root Forced-Edge Equivalence & Complete Closure of All 4 Exceptions (`2521, 8761, 21121, 31249`)**:
     - `gp_edge_type2_iff_local_odd_root` (`↔`), `gp_edge_iff_local_odd_root` (`↔`): At any source-failing vertex `q`, an odd non-residue prime `r < p` is a child iff `∃` odd `t0 < r` with `sigma4 q * q * t0^2 < 3 * p` and `(p + sigma4 q * q * t0^2) % r = 0` (factorization-free local condition `F_loc`).
     - `parallax_forced_edge_Tq_plus_2_init` (`→`): First Lean formalization (and pure-`Init`, zero-Mathlib proof) of ParallaxSol's `>>14` character-only `r ≤ T_q + 2` forced-edge theorem.
     - `QleastSquareTypeII_2521_and_8761`, `QleastSquareTypeII_21121_and_31249`: Unconditional pure-`Init` proofs of `QleastSquareTypeII` and `QleastSquare` for all 4 exceptions (`2521, 8761, 21121, 31249`) of `>>11`–`>>15`.
  4. **Automatic-Divisor Sink Machine & Multi-Root Unconditional `QleastSquareTypeII` Theorems**:
     - `auto_divisor_sink_sound` (`→`), `vertex23_type2_universal_sink` (`→`): At `q = 23, t = 1` (`c = 23`), automatic divisors `g ∈ {6, 12, 18}` of `(p + 23)/4` prove `GpSourceSuccessTypeII p 23 1` unconditionally across `1,488 / 1,584` (`93.94%`) of hard-prime QNR classes with `(23/p) = -1`.
     - `root17_multi_relay_QleastSquareTypeII` (`→`) and `multi_root_relay_to_23_QleastSquareTypeII` (`→`): Unconditional pure-`Init` `QleastSquareTypeII` and `QleastSquare` theorems across the dominant root `ℓ = 17` (`63.46%` of root-failing primes) and 9 additional roots `ℓ ∈ {11, 13, 19, 23, 29, 31, 41, 47, 59}` into sink `23` (covering `2,662 / 7,209 = 36.93%` of all root-failing primes `≤ 5×10^7` with **one** sink `q = 23` in Lean, and `6,491 / 7,209 = 90.04%` across 7 sinks / `6,948 / 7,209 = 96.38%` across 19 sinks via Theorem 20's mod-`20160` automatic-divisor table).

- **Computationally Verified for `p ≤ 5 × 10^7` (`verify_20261208.py`, 93,457 hard primes / 7,209 two-branch root-failing primes / 14,055 Type-II-only root-failing primes)**:
  - `93,457 / 93,457` (`100%`) hard primes `≤ 5 × 10^7` succeed at `t = 1` (`c = σ(q) q`) on some vertex `q ∈ V_p` by Type II alone.
  - `0` violations of `11 * c ≤ p + 36` across all Type II hits, `0` violations of `19 * c ≤ p + 100` outside `p % 11 ∈ {7, 8, 10}`, and `0` violations of `(c / p) = -(d / p)`.
  - Factorization-free local-root closure `F_loc(T_q + 26)` leaves **`0 / 7,209`** two-branch exceptions and **`0 / 14,055`** Type-II-only exceptions up to `5 × 10^7`.

- **Unproven (Global Open Bottleneck)**:
  - Unconditional global `∀ p, ES p` and `∀ p, QleastSquareTypeII p` remain **open** (`未証明`). In the dual `(J, d)` coordinates, global `ES(p)` reduces to ruling out simultaneous local avoidance of divisors `r ≡ -1 (mod 4m)` across shifted primes `p + 4m^2`, and `t = 1` `V_p` Type II reduces to pointwise prime/3-prime hits among `(p + 4d)/(4J - 1)` for `d ∣ J^2` with `(d/p) = +1`.

## 2. Reproducible Verification Commands

```bash
# 1. Pure-Init Lean 4.34.0 verification (zero external imports, zero sorryAx, exit 0)
lean Research/Part2MetaTrunk20261208/Part2MetaTrunk20261208.lean

# 2. Standalone Python 3 verification up to p <= 5e7 (~35s, stdlib only, exit 0)
python3 Research/Part2MetaTrunk20261208/verify_20261208.py

# 3. Checksum verification
(cd Research/Part2MetaTrunk20261208 && sha256sum -c SHA256SUMS)
```
