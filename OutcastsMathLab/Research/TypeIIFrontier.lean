import OutcastsMathLab.Research.ESReduction
import Mathlib.Tactic.NormNum.Prime

/-!
# The Type II frontier: one open statement, and a refuted sub-family

Known mathematics, collected so that the open part of the Erdős–Straus conjecture is a single
named statement.  This file does **not** prove the conjecture.

* `es_of_two_divisors` : if `4 x = n + c` and two divisors `d₁, d₂` of `x` have `c ∣ d₁ + d₂`,
  then `ES n` (the elementary criterion behind Type II solutions; Dahan's witnesses are the case
  `d₁ = u`, `d₂ = t`).
* `es_of_residue_dvd` : the one-divisor case `d₂ = 1`, written as `4 e ∣ n + r`, `r ∣ e + 1`.
* `residue_family_bound`, `residue_eq` : that family is finite for each `n` (`3 e ≤ n + 1`) and
  `r` is the least residue of `-n` modulo `4 e`.
* `no_residue_2521` : the one-divisor family is empty for `n = 2521`, so it cannot be the target
  (the same prime refutes the `u = 1` candidate in PR #4).
* `TypeIITarget` (open) and `es_all_of_TypeIITarget` : the two-divisor statement for the primes in
  the six classes modulo 840 implies the conjecture for every `n ≥ 2`.
-/

namespace OutcastsMathLab.Research.TypeIIFrontier

open OutcastsMathLab.Research.ESReduction

/-- **Two-divisor criterion.** `4 x = n + c`, `d₁ ∣ x`, `d₂ ∣ x`, `d₁ + d₂ = c k` give
`4/n = 1/x + 1/(n (x/d₁) k) + 1/(n (x/d₂) k)`. -/
theorem es_of_two_divisors {n x c d₁ d₂ k : ℕ} (hn : 0 < n) (hc : 4 * x = n + c)
    (h₁ : d₁ ∣ x) (h₂ : d₂ ∣ x) (hsum : d₁ + d₂ = c * k) : ES n := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  have hx : 0 < x := by omega
  have ha₁p : 0 < a₁ := by
    rcases Nat.eq_zero_or_pos a₁ with h | h
    · rw [h, Nat.mul_zero] at ha₁; omega
    · exact h
  have ha₂p : 0 < a₂ := by
    rcases Nat.eq_zero_or_pos a₂ with h | h
    · rw [h, Nat.mul_zero] at ha₂; omega
    · exact h
  have hkp : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hsum
      have hd : d₁ = 0 := by omega
      rw [hd, Nat.zero_mul] at ha₁; omega
    · exact h
  have e1 : x * a₂ = d₁ * a₁ * a₂ := by rw [ha₁]
  have e2 : x * a₁ = d₂ * a₂ * a₁ := by rw [ha₂]
  have key : 4 * x * a₁ * a₂ * k = x * a₁ + x * a₂ + n * a₁ * a₂ * k := by
    calc 4 * x * a₁ * a₂ * k = (n + c) * a₁ * a₂ * k := by rw [hc]
      _ = n * a₁ * a₂ * k + (c * k) * a₁ * a₂ := by ring
      _ = n * a₁ * a₂ * k + (d₁ + d₂) * a₁ * a₂ := by rw [← hsum]
      _ = x * a₁ + x * a₂ + n * a₁ * a₂ * k := by rw [e1, e2]; ring
  refine ⟨x, n * a₁ * k, n * a₂ * k, hx, by positivity, by positivity, ?_⟩
  calc 4 * x * (n * a₁ * k) * (n * a₂ * k) = n * n * k * (4 * x * a₁ * a₂ * k) := by ring
    _ = n * n * k * (x * a₁ + x * a₂ + n * a₁ * a₂ * k) := by rw [key]
    _ = n * (x * (n * a₁ * k) + x * (n * a₂ * k) + n * a₁ * k * (n * a₂ * k)) := by ring

/-- **One-divisor family** (`d₂ = 1`): `4 e ∣ n + r` and `r ∣ e + 1` give `ES n`. -/
theorem es_of_residue_dvd {n e r : ℕ} (hn : 0 < n) (h4 : 4 * e ∣ n + r) (hd : r ∣ e + 1) :
    ES n := by
  obtain ⟨m, hm⟩ := h4
  obtain ⟨k, hk⟩ := hd
  exact es_of_two_divisors (x := e * m) (c := r) (d₁ := e) (d₂ := 1) (k := k) hn
    (by rw [← Nat.mul_assoc]; omega) (Dvd.intro m rfl) (one_dvd _) hk

/-- The one-divisor family is finite for each `n`: `3 e ≤ n + 1`. -/
theorem residue_family_bound {n e r : ℕ} (he : 0 < e) (hr : 0 < r) (h4 : 4 * e ∣ n + r)
    (hd : r ∣ e + 1) : 3 * e ≤ n + 1 := by
  have h1 : r ≤ e + 1 := Nat.le_of_dvd (by omega) hd
  have h2 : 4 * e ≤ n + r := Nat.le_of_dvd (by omega) h4
  omega

/-- `r` below `m` with `m ∣ n + r` is the least residue of `-n` modulo `m`. -/
theorem residue_eq {n m r : ℕ} (hm : 0 < m) (hrm : r < m) (h : m ∣ n + r) :
    r = (m - n % m) % m := by
  have hlt : n % m < m := Nat.mod_lt _ hm
  have hdiv : m ∣ n % m + r := by
    have hmod : n % m + m * (n / m) = n := Nat.mod_add_div n m
    have : n + r = (n % m + r) + m * (n / m) := by omega
    rw [this] at h
    exact (Nat.dvd_add_left (dvd_mul_right m (n / m))).1 h
  obtain ⟨q, hq⟩ := hdiv
  have hq2 : q < 2 := by
    by_contra hc
    have : m * 2 ≤ m * q := Nat.mul_le_mul_left m (by omega)
    omega
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · have h0 : r = 0 := by omega
    have h0' : n % m = 0 := by omega
    rw [h0, h0', Nat.sub_zero, Nat.mod_self]
  · have hpos : 0 < n % m := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxRecDepth 100000 in
/-- The finite check behind `no_residue_2521`: for `1 ≤ e ≤ 840` the least residue `r` of
`-2521` modulo `4 e` is `0` or does not divide `e + 1`. -/
theorem residue_check_2521 :
    ∀ e, e < 841 → 0 < e →
      ¬ (0 < (4 * e - 2521 % (4 * e)) % (4 * e) ∧
          (4 * e - 2521 % (4 * e)) % (4 * e) ∣ e + 1) := by
  decide +kernel

/-- **The one-divisor family is empty at `n = 2521`** (a prime `≡ 1 (mod 840)`). -/
theorem no_residue_2521 :
    ¬ ∃ e r, 0 < e ∧ 0 < r ∧ 4 * e ∣ 2521 + r ∧ r ∣ e + 1 := by
  rintro ⟨e, r, he, hr, h4, hd⟩
  have hb := residue_family_bound he hr h4 hd
  have h1 : r ≤ e + 1 := Nat.le_of_dvd (by omega) hd
  have hrr := residue_eq (by omega : 0 < 4 * e) (by omega : r < 4 * e) h4
  exact residue_check_2521 e (by omega) he ⟨hrr ▸ hr, hrr ▸ hd⟩

theorem prime_2521 : Nat.Prime 2521 := by norm_num

theorem hard_2521 : 2521 % 840 ∈ hardResidues := by decide

/-- **The open statement.** Every prime in the six classes modulo 840 has a two-divisor
representation. -/
def TypeIITarget : Prop :=
  ∀ p, p.Prime → p % 840 ∈ hardResidues →
    ∃ x d₁ d₂ k, p < 4 * x ∧ d₁ ∣ x ∧ d₂ ∣ x ∧ d₁ + d₂ = (4 * x - p) * k

/-- `TypeIITarget` implies the Erdős–Straus conjecture for every `n ≥ 2`. -/
theorem es_all_of_TypeIITarget (h : TypeIITarget) : ∀ n, 2 ≤ n → ES n := by
  refine es_all_iff_hard_primes.2 ?_
  intro p hp hh
  obtain ⟨x, d₁, d₂, k, hpx, h₁, h₂, hs⟩ := h p hp hh
  exact es_of_two_divisors hp.pos (c := 4 * x - p) (by omega) h₁ h₂ hs

/-- The one-divisor version of the target is false. -/
theorem residue_target_false :
    ¬ ∀ p, p.Prime → p % 840 ∈ hardResidues →
      ∃ e r, 0 < e ∧ 0 < r ∧ 4 * e ∣ p + r ∧ r ∣ e + 1 :=
  fun h => no_residue_2521 (h 2521 prime_2521 hard_2521)

end OutcastsMathLab.Research.TypeIIFrontier

#print axioms OutcastsMathLab.Research.TypeIIFrontier.es_of_two_divisors
#print axioms OutcastsMathLab.Research.TypeIIFrontier.es_of_residue_dvd
#print axioms OutcastsMathLab.Research.TypeIIFrontier.residue_family_bound
#print axioms OutcastsMathLab.Research.TypeIIFrontier.residue_eq
#print axioms OutcastsMathLab.Research.TypeIIFrontier.residue_check_2521
#print axioms OutcastsMathLab.Research.TypeIIFrontier.no_residue_2521
#print axioms OutcastsMathLab.Research.TypeIIFrontier.es_all_of_TypeIITarget
#print axioms OutcastsMathLab.Research.TypeIIFrontier.residue_target_false
