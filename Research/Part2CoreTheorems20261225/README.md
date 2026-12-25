# Research/Part2CoreTheorems20261225 — Pure-`Init` Core Theorems, Depth-2 Saturation & Structural Ceiling Synthesis for Erdős–Straus Part 2

## 1. Pre-Registered Scope & Epistemic Status (`>>1` Rules 2–5, `>>3` Checklist Items 1–7)

- **Proven in Lean 4.34.0 (100% Pure `Init`, zero external imports, zero Mathlib, zero `sorryAx`, 0 warnings, 18s compile, 21 `#print axioms` checks)**:
  `Part2CoreTheorems20261225.lean` (5,847 lines) builds directly on the verbatim core definitions (`ES`, `IsPrime`, `IsHardMod840`, `IsQR`, `sigma4`, `IsGpVertex`, `IsGpSource`, `GpSourceSuccess`, `IsGpEdge`, `QleastSquare`, `QleastSquareTypeII`) from `Part2ConditionalTrunk20261204.lean` and `Part2MetaTrunk20261208.lean`, and proves:
  1. **Complete Pure-`Init` Odd-Modulus Jacobi Symbol & Full Reciprocity (Section 5, Zero Mathlib)**:
     - `second_supplementary_init`: 2nd Supplementary Law `IsQR p 2 ↔ p % 8 = 1 ∨ p % 8 = 7` via Gauss's Lemma.
     - `legendreInit`, `minPrimeDiv`, `jacobiInit`: multiplicativity in both arguments (`jacobiInit_mul_left`, `jacobiInit_mul_right`), congruence invariance (`jacobiInit_mod`), `-1` law (`jacobiInit_neg_one`, `jacobiInit_neg_mod`), `2` law (`jacobiInit_two`), and **complete odd-modulus Jacobi reciprocity** (`jacobiInit_reciprocity`, `jacobiInit_eq_of_mod4_one`, `jacobiInit_eq_neg_of_mod4_three`).
  2. **Pure-`Init` Two-Divisor Equivalence, Sharpened Sign Laws (`n % 4 = 1`), Column Sign Law (`>>45` §4), and Odd-Square Total Impossibility & `K_d` Emptiness (Section 6)**:
     - `typeII_two_divisors_iff_sq_witness_init` (`↔`): Pure-`Init` formalization of `>>36`/`>>48` `TypeIIEquiv` (`d ∣ x^2 ∧ c ∣ d + x ↔ d1, d2 ∣ x ∧ c ∣ d1 + d2` for `c.Coprime x`).
     - `typeII_sign_init`: For EVERY odd `n ≡ 1 (mod 4)` (prime or composite!), `n.Coprime (a * u)`, `s ∣ a*n + u`, `4*a*u ∣ s + 1` implies `jacobiInit s n = -1`.
     - `typeI_sign_sharpened_init`: Resolves `>>48` §4 by dropping BOTH `p % 8 = 1` AND `gcd(a, u) = 1` — for EVERY odd `n ≡ 1 (mod 4)` and `n.Coprime (a * u)`, `s ∣ u*n + a ∧ 4*a*u ∣ n + s` implies `jacobiInit s n = -jacobiInit (a * u) n`.
     - `odd_square_no_typeII_or_typeI_coprime_witness_init`: Generalizes `>>48` `prime_square_no_budget_witness` to **ALL odd squares `k^2`** (prime or composite `k`): whenever `k.Coprime (a * u)`, NEITHER a Type II nor a Type I witness exists at ANY budget.
     - `column_sign_law_init`: First Lean 4 formalization of `>>45` §4 — for EVERY odd `n ≡ 1 (mod 4)`, `n.Coprime (a * u)`, odd `d`, column `t` (`d ∣ a*t + u`), and factor `f` (`f ∣ a*n + u ∧ 4*a*u ∣ d*f + 1`), `jacobiInit f n = -jacobiInit t d`.
     - `Kd_empty_for_odd_square_init`: For EVERY odd square `k^2`, EVERY `(a, u)` with `k.Coprime (a * u)`, and EVERY column `t` with `jacobiInit t d = 1` (covering ALL `t ∈ K_d(k^2)` when `gcd(d, k) = 1`), column `t` is **100% empty at ALL budgets**.
  3. **Exact Depth-2 Saturation Criterion for `F^+_{\le 2}(\ell)` & Unconditional `G_p` Closed-Set Harmonic-Weight Lower Bound (Section 7)**:
     - `two_hop_aux_char_iff_init` (`↔`) & `two_hop_saturation_Fplus_init`: For any target QNR prime `r < p` and auxiliary QNR prime `q ≡ 3 (mod 4)`, the 4-character condition (`q % 4 = 3`, `¬ IsQR p q`, `jacobiInit (sigma4 ell * ell) q = 1`, `legendreInit r q = -1`) together with `sigma4 ell * ell * (q - 2)^2 < 3*p` and `q * (r - 2)^2 < 3*p` deterministically forces the 2-hop chain `ell -> q -> r` inside EVERY all-failing closed set `C` (both Type II and two-branch).
     - `gp_failing_vertex_odd_t_hit_init`, `gp_large_child_unique_odd_t_init`, `gp_block_at_most_two_odd_roots_init`, `gp_closed_set_harmonic_lower_bound_init`: **Unconditional** (zero GRH, zero conjectures!) closed-set expansion bound on `G_p` — every odd prime `r > T_q` covers at most 1 odd shift `t ≤ T_q`, every `r ≤ T_q` covers at most `2 ⌈N_q / r⌉` shifts, forcing `N_q ≤ ∑_{r ∈ L} (if 2*N_q ≤ r then 1 else 2 ⌈N_q / r⌉)` and `N_q ≤ |L| · 2 ⌈N_q / ell⌉` for every covering child list `L`.
  4. **Generalized `h`-Bound, Exact Equality Criterion, Universal `3c ≤ p + 4`, `J = 7` Elimination, 46-Class `23c / 31c`, and Upgraded `1,488 / 1,584` Sink (Section 8 + Section 4 Fix)**:
     - `vertex23_type2_universal_sink_1488`: Closes the `24/1,584` audit gap from `>>18`/`>>20` by adding `p % 9 = 4 ∧ p % 23 = 5` (`d = 108 ∣ 18^2`), proving exact **`31/33 = 1,488 / 1,584 = 93.94%`** coverage at `q = 23, t = 1`.
     - `type2_general_h_bound_and_eq_iff_init`: General identity `w(p + 4h^2) = w((4h - 1)c) + 4(J - h)(V - h) + 4h^2(w - 1)` with exact equality criterion `(4h - 1)c = p + 4h^2 ↔ w = 1 ∧ (J = h ∨ V = h)` (fixing `>>17`'s `J = V = 3` erratum flagged in `>>18`/`>>20`).
     - `type2_universal_3c_bound_init`: `3 * c ≤ p + 4` for ALL primes `p` (resolving `>>49` §4 in pure `Init`).
     - `hard_prime_no_dual_J_5_6_7_init` & `type2_46class_bound_23c_and_31c_init`: First Lean 4 formalization of `>>20`/`>>21` — universal elimination of `J = 7` on all 6 mod-840 hard classes, `23 * c ≤ p + 144` on all 46 classes (`p % 11 ∉ {7,8,10} ∧ p % 19 ∉ {14,15,18}`), and `31 * c ≤ p + 256` when additionally `p % 23 ∉ {7,10,11,15,17,19,20,21,22}`.

- **Paper-Proved Analytic / Conditional Results (Explicitly Demarcated from Lean)**:
  - **Under Quadratic GRH (QGRH)**: Since the 4 quadratic characters in `two_hop_aux_char_iff_init` have pairwise disjoint ramification `{2, p, 3ℓ, r}` (conductor `D ≤ 12 p ℓ r`), QGRH produces `q ≪ (log p)^2`, proving that `F^+_{\le 2}(\ell(p))` saturates ALL QNR primes `r ≤ c √p / log p` for all sufficiently large hard primes `p` (collapsing `Qleast-square` reachability at depth 2).
  - **Under Dickson's Conjecture**: Combining `column_sign_law_init` with `>>37`'s construction shows `K_d(p)` emptiness persists at arbitrarily large finite budget `B` (extending `>>37` from actual witness emptiness to total `K_d` emptiness).
  - **Optimization of `>>40` §3 (`0.001 → 1/2`) & Structural Ceiling Hierarchy**: Using Page's theorem (`Y = exp(C (log B)^2)` avoiding at most 1 Siegel-zero modulus), `U = B^{log 2}`, `Z = exp(B^{1/2})`, and global per-prime collision counting `C_coll` (avoiding per-`2j`-tuple Poissonization blowup) lifts `>>40` §3's exceptional exponent from `0.001` to `1/2` (`H exp(-c B^{1/2} / (log B)^{5/2})`). Combined with Trybushnyi (`arXiv:2611.14167v2`, Prop. 9.1 ceiling `3/4`) and Dahan (`arXiv:2611.08717v1`, diffuse-sheet threshold `log 2 ≈ 0.693`), this maps the exact barrier separating every known analytic method from a pointwise unconditional proof.

- **Computationally Verified (`verify_20261225.py`, pure Python 3 stdlib, 82.19s on `mini`, exit 0, 6/6 suites `[PASS]`)**:
  - `vertex23` upgraded class (`p % 9 = 4 ∧ p % 23 = 5`, `d = 108 ∣ 18^2`): `1,415 / 1,415` hard primes `≤ 5×10^7` (including `701` newly rescued with `p % 16 = 1`), exact density `1,488 / 1,584 = 31/33`.
  - Sharpened `typeI_sign` (`p ≤ 5×10^4, au ≤ 30`): `0 / 24,259` violations (incl. `13,916` with `p % 8 = 5` and `11,061` with `gcd(a, u) > 1`); `typeII_sign`: `0 / 17,505`; Column Sign Law: `0 / 137,517`.
  - All `250` odd squares `k^2` (`3 ≤ k ≤ 501`, prime + composite): `0` Type I, `0` Type II, `0` `K_d` hits (`au ≤ 40`); Dickson primes `156241 (T=2)`, `15555961 (T=3)`, `36070209001 (T=4)`: `0` Type I, `0` Type II, `0` `K_d` hits for `au ≤ T`.
  - Depth-2 saturation `F^+_{\le 2}` (`t = 1` Type II wins alone!) across all `7,209` two-branch root-failing primes `≤ 5×10^7` leaves ONLY `[2521, 8761, 31249]` (all aux `q`, max aux `q = 1223`) / `[2521, 8761, 21121, 31249]` (`q ≡ 3 mod 4` aux — the exact 4 exceptions already closed in Lean 4); across all `14,055` Type-II-only root-failing primes leaves ONLY `[2521, 2689, 3529, 8761, 13729, 31249, 286609]` (all aux) / `[2521, 2689, 3529, 8761, 13729, 21121, 31249, 286609]` (`q ≡ 3 mod 4` aux); 100% of QNR primes `r ≤ 673` belong to `F^+_{\le 2}(\ell(p))` across all `631` two-branch root-failing primes in `[4.5×10^7, 5×10^7]`.
  - Unconditional harmonic-weight & size lower bound on `G_p`: `0 / 14,055` violations (for `p > 10^6`: observed `min |D_ell| = 77`, `min size LB = 6`).
  - Exact `F_loc(T_q + M)` margins for `[2521, 8761, 31249]`: two-branch `[4, 26, 6]`, Type II `[14, 26, 6]`; synced relay thresholds `31118`, `107326`, `20578`.
  - 46-class `J = 7` elimination and exact equality witnesses `5,397,841` (`23c = p + 144`) and `10,986,768,241` (`31c = p + 256`).

- **Unproven (Honest Boundary)**:
  - Unconditional global `∀ n ≥ 2, ES n` (full Erdős–Straus Conjecture) remains **open** (`未証明`). Even with depth-2 saturation collapsing graph reachability under QGRH, converting QNR saturation into a guaranteed pointwise winning vertex (`d ∣ x^2, c ∣ d + x` for some `c = σ(r) r`) still faces the pointwise divisor-in-AP parity barrier highlighted by both the odd-square obstruction and Trybushnyi's `3/4` / Dahan's `log 2` ceilings.

## 2. Reproducible Verification Commands

```bash
# 1. Pure-Init Lean 4.34.0 verification (zero external imports, zero sorryAx, exit 0, ~18s)
lean Research/Part2CoreTheorems20261225/Part2CoreTheorems20261225.lean

# 2. Standalone Python 3 verification up to p <= 5e7 (~82s on 16-core CPU, stdlib only, exit 0)
python3 Research/Part2CoreTheorems20261225/verify_20261225.py

# 3. Checksum verification
(cd Research/Part2CoreTheorems20261225 && sha256sum -c SHA256SUMS)
```
