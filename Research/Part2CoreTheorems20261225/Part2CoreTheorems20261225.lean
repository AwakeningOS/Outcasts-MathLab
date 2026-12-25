/-
  Part2CoreTheorems20261225.lean
  Standalone Lean 4 (v4.34.0, pure Init, zero external imports, no sorry/admit/axiom/unsafe/native_decide)
  Core Structural & Obstruction Theorems for Outcasts Erdős–Straus Part 2 (`>>1`–`>>50`):

    Sections 1–4 (Pure-`Init` Foundation, verbatim core definitions from `Part2ConditionalTrunk20261204.lean`):
      - Mod-840 & Mod-11 reductions, Dual `(J, d)` bijection & `11c <= p+36` / `19c <= p+100`,
        Wilson, Euler Criterion, Gauss Lemma, Full Prime Quadratic Reciprocity,
        Exact Local-Root Forced-Edge Equivalence, & ParallaxSol `r <= T_q + 2`.

    Section 5 (2nd Supplementary Law & Complete Pure-`Init` Jacobi Symbol + Reciprocity, Zero Mathlib):
      - `second_supplementary_init` (`IsQR p 2 <-> p % 8 = 1 \/ p % 8 = 7`)
      - `jacobiInit` (odd-modulus Jacobi symbol via least prime divisor) with multiplicativity,
        congruence invariance, squares, `-1` law, `2` law, and full odd-modulus reciprocity.

    Section 6 (Pure-`Init` `TypeIIEquiv`, Sharpened `SignLemma`, `>>45` Column Sign Law, & `K_d` Odd-Square Obstruction):
      - `typeII_two_divisors_iff_sq_witness_init` & `typeII_two_divisors_shift_le_init` (`3*c <= p + 4`)
      - `typeII_sign_init` & `typeI_sign_sharpened_init` (ALL `n % 4 = 1`, `n.Coprime (a*u)`, no `n % 8 = 1` or `gcd(a,u)=1`)
      - `odd_square_no_typeII_witness_init` & `prime_square_typeI_dvd_init`
      - `column_sign_law_init` (`>>45` §4: `(f / n) = -(t / d)`)
      - `Kd_empty_for_odd_square_init` (for every odd square `k^2`, ALL columns `t` with `(t/d) = 1` are empty for all budgets!)

    Section 7 (Depth-2 `F^+_{<=2}` Saturation Criterion, 4-Character QR Equivalence, & Unconditional `G_p` Expansion):
      - `two_hop_saturation_Fplus_init` & `two_hop_aux_char_iff_init`
      - `gp_failing_vertex_odd_t_hit_init` (every odd `t <= T_q` has `(x_t/p) = -1` and forces a child `r in D_q`)
      - `gp_large_child_unique_odd_t_init` (every child `r > T_q` covers at most 1 odd `t <= T_q`)
      - `gp_block_at_most_two_odd_roots_init` & `gp_closed_set_harmonic_lower_bound_init`

    Section 8 (General `h`-Bound & Exact Equality, 46-Class `23c<=p+144`/`31c<=p+256`, & `vertex23` 1488/1584 Fix):
      - `type2_general_h_bound_and_eq_iff_init` (`w = 1 /\ (J = h \/ V = h)`)
      - `hard_prime_no_dual_J_7_init`, `type2_46class_bound_23c_init`, `type2_46class_bound_31c_init`
      - `vertex23_type2_universal_sink_1488` (`1488/1584 = 93.94%`, adding `p%9=4 /\ p%23=5` via `d=108`)
-/

/-! ### Core Definitions (Verbatim Compatible with `Part2ConditionalTrunk20261204.lean`) -/

/-- Erdős–Straus equation in cleared-denominator form (`4 / n = 1 / x + 1 / y + 1 / z`). -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + x * z + y * z)

/-- Elementary primality predicate in pure `Init`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Mordell's 6 hard residue classes modulo 840 (`{1, 121, 169, 289, 361, 529}`). -/
def IsHardMod840 (n : Nat) : Prop :=
  let r := n % 840
  r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529

/-- Quadratic residue predicate modulo `p`: `∃ r < p, (r * r) % p = a % p`. -/
def IsQR (p a : Nat) : Prop :=
  ∃ r : Nat, r < p ∧ (r * r) % p = a % p

/-- Graph `G_p` definitions matching `>>2` Section B verbatim. -/
def sigma4 (q : Nat) : Nat := if q % 4 = 3 then 1 else 3

def IsGpVertex (p q : Nat) : Prop :=
  IsPrime q ∧ 3 ≤ q ∧ q < p ∧ ¬ IsQR p q

def IsGpSource (p q t : Nat) : Prop :=
  t % 2 = 1 ∧ 0 < t ∧ sigma4 q * q * t * t < 3 * p

def GpSourceSuccess (p q t : Nat) : Prop :=
  let c := sigma4 q * q * t * t
  let x := (p + c) / 4
  ∃ d : Nat, 0 < d ∧ d ∣ x * x ∧ ((d + x) % c = 0 ∨ (d + p * x) % c = 0)

def IsGpEdge (p q r : Nat) : Prop :=
  ∃ t : Nat, IsGpSource p q t ∧ ¬ GpSourceSuccess p q t ∧
    IsPrime r ∧ ¬ IsQR p r ∧ r ∣ ((p + sigma4 q * q * t * t) / 4)

def QleastSquare (p : Nat) : Prop :=
  ∀ ell : Nat, IsGpVertex p ell → (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) →
    ¬ ∃ C : Nat → Prop,
      (∀ q : Nat, C q → IsGpVertex p q) ∧
      C ell ∧
      (∀ q t : Nat, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t) ∧
      (∀ q r : Nat, C q → IsGpEdge p q r → C r)

/-- Type-II-only Graph `G_p^II` definitions matching `>>10` §2 verbatim. -/
def GpSourceSuccessTypeII (p q t : Nat) : Prop :=
  let c := sigma4 q * q * t * t
  let x := (p + c) / 4
  ∃ d : Nat, 0 < d ∧ d ∣ x * x ∧ (d + x) % c = 0

def IsGpEdgeTypeII (p q r : Nat) : Prop :=
  ∃ t : Nat, IsGpSource p q t ∧ ¬ GpSourceSuccessTypeII p q t ∧
    IsPrime r ∧ ¬ IsQR p r ∧ r ∣ ((p + sigma4 q * q * t * t) / 4)

def QleastSquareTypeII (p : Nat) : Prop :=
  ∀ ell : Nat, IsGpVertex p ell → (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) →
    ¬ ∃ C : Nat → Prop,
      (∀ q : Nat, C q → IsGpVertex p q) ∧
      C ell ∧
      (∀ q t : Nat, C q → IsGpSource p q t → ¬ GpSourceSuccessTypeII p q t) ∧
      (∀ q r : Nat, C q → IsGpEdgeTypeII p q r → C r)

/-! ### Bounded Combinators -/

def countLt (n : Nat) (P : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => countLt n' P + (if P n' then 1 else 0)

def anyLt (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => false
  | n' + 1 => anyLt n' P || P n'

theorem anyLt_iff (n : Nat) (P : Nat → Bool) :
    anyLt n P = true ↔ ∃ j : Nat, j < n ∧ P j = true := by
  induction n with
  | zero => simp [anyLt]
  | succ n' ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, hpj⟩ | hpn)
      · exact ⟨j, by omega, hpj⟩
      · exact ⟨n', by omega, hpn⟩
    · rintro ⟨j, hj, hpj⟩
      by_cases hjeq : j = n'
      · subst hjeq; exact Or.inr hpj
      · exact Or.inl ⟨j, by omega, hpj⟩

theorem dvd_sub_of_mod_eq {x y p : Nat} (hle : x ≤ y) (hmod : x % p = y % p) :
    p ∣ y - x := by
  refine ⟨y / p - x / p, ?_⟩
  have hq : x / p ≤ y / p := Nat.div_le_div_right hle
  have hd1 := Nat.div_add_mod x p
  have hd2 := Nat.div_add_mod y p
  rw [Nat.mul_sub_left_distrib]
  omega

/-! ### Section 1: Self-Contained Mod-840 & Mod-11 Hard-Prime Reduction in Pure `Init` -/

theorem es_mul_right (d m : Nat) (hd : ES d) (hm : 0 < m) : ES (d * m) := by
  rcases hd with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have hl : 4 * (x * m) * (y * m) * (z * m) = (4 * x * y * z) * (m * m * m) := by ac_rfl
  have hr : (d * m) * ((x * m) * (y * m) + (x * m) * (z * m) + (y * m) * (z * m)) =
      (d * (x * y + x * z + y * z)) * (m * m * m) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
  rw [hl, hr, heq]

def minDivFrom (n k fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if k ∣ n then k else minDivFrom n (k + 1) fuel'

theorem minDivFrom_spec (n k fuel : Nat) (hk : 2 ≤ k) (hkn : k ≤ n) (hfuel : n - k ≤ fuel)
    (hno : ∀ d : Nat, 2 ≤ d → d < k → ¬ (d ∣ n)) :
    IsPrime (minDivFrom n k fuel) ∧ (minDivFrom n k fuel) ∣ n := by
  induction fuel generalizing k with
  | zero =>
    have hkeq : k = n := by omega
    subst hkeq
    simp only [minDivFrom]
    refine ⟨⟨hk, ?_⟩, Nat.dvd_refl k⟩
    intro d hdvd
    have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdvd
    by_cases hd1 : d ≤ 1
    · cases d with
      | zero => rcases hdvd with ⟨q, hq⟩; simp at hq; omega
      | succ d' => exact Or.inl (by omega)
    · by_cases hdk : d = k
      · exact Or.inr hdk
      · exfalso; exact hno d (by omega) (by omega) hdvd
  | succ fuel' ih =>
    simp only [minDivFrom]
    split
    · next hdvd =>
      refine ⟨⟨hk, ?_⟩, hdvd⟩
      intro d hdd
      have hdle : d ≤ k := Nat.le_of_dvd (by omega) hdd
      by_cases hd1 : d ≤ 1
      · cases d with
        | zero => rcases hdd with ⟨q, hq⟩; simp at hq; omega
        | succ d' => exact Or.inl (by omega)
      · by_cases hdk : d = k
        · exact Or.inr hdk
        · exfalso; exact hno d (by omega) (by omega) (Nat.dvd_trans hdd hdvd)
    · next hndvd =>
      have hklt : k < n := by
        by_cases heq : k = n
        · subst heq; exact absurd (Nat.dvd_refl k) hndvd
        · omega
      apply ih (k + 1) (by omega) (by omega) (by omega)
      intro d hd2 hdlt hdd
      by_cases hdek : d = k
      · subst hdek; exact hndvd hdd
      · exact hno d hd2 (by omega) hdd

theorem exists_prime_factor_of_ge_two (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  refine ⟨minDivFrom n 2 n, ?_⟩
  apply minDivFrom_spec n 2 n (by decide) hn (by omega)
  intro _ _ hdlt; omega

theorem es_of_dahan_witness (n a u s t v : Nat)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hst : s * t = a * n + u) (hs1 : s + 1 = 4 * a * u * v) :
    ES n := by
  let x := u * v * t
  let y := a * u * v * n
  let z := a * v * t * n
  refine ⟨x, y, z, Nat.mul_pos (Nat.mul_pos hu hv) ht,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hu) hv) hn,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hv) ht) hn, ?_⟩
  have hl : 4 * x * y * z = ((4 * a * u * v) * t) * (a * u * v * v * t * n * n) := by
    dsimp only [x, y, z]; ac_rfl
  have hr : n * (x * y + x * z + y * z) =
      (u + t + a * n) * (a * u * v * v * t * n * n) := by
    dsimp only [x, y, z]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
  have hmid : (4 * a * u * v) * t = u + t + a * n := by
    rw [← hs1, Nat.add_mul, Nat.one_mul, hst]; omega
  rw [hl, hr, hmid]

def mod840Check (r : Nat) : Bool :=
  (r % 2 == 0) || (r % 3 == 0) || (r % 5 == 0) || (r % 7 == 0) ||
  (r % 4 == 3) || (r % 8 == 5) || (r % 3 == 2) ||
  (r % 15 == 7) || (r % 15 == 13) || (r % 7 == 3) || (r % 7 == 5) || (r % 7 == 6) ||
  (r == 1) || (r == 121) || (r == 169) || (r == 289) || (r == 361) || (r == 529)

def anyRange (start fuel : Nat) (P : Nat → Bool) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 => P start || anyRange (start + 1) fuel' P

theorem anyRange_iff (start fuel : Nat) (P : Nat → Bool) :
    anyRange start fuel P = true ↔ ∃ j : Nat, start ≤ j ∧ j < start + fuel ∧ P j = true := by
  induction fuel generalizing start with
  | zero =>
    simp only [anyRange, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, _⟩; omega
  | succ fuel' ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · rintro (hps | ⟨j, hj1, hj2, hpj⟩)
      · exact ⟨start, by omega, by omega, hps⟩
      · exact ⟨j, by omega, by omega, hpj⟩
    · rintro ⟨j, hj1, hj2, hpj⟩
      by_cases hjeq : j = start
      · subst hjeq; exact Or.inl hpj
      · exact Or.inr ⟨j, by omega, by omega, hpj⟩

theorem no_uncovered_0 : anyRange 0 210 (fun r => !(mod840Check r)) = false := by decide
theorem no_uncovered_210 : anyRange 210 210 (fun r => !(mod840Check r)) = false := by decide
theorem no_uncovered_420 : anyRange 420 210 (fun r => !(mod840Check r)) = false := by decide
theorem no_uncovered_630 : anyRange 630 210 (fun r => !(mod840Check r)) = false := by decide

theorem mod840Check_of_lt (r : Nat) (hr : r < 840) : mod840Check r = true := by
  cases h : mod840Check r with
  | true => rfl
  | false =>
    by_cases h1 : r < 210
    · have hex : anyRange 0 210 (fun j => !(mod840Check j)) = true :=
        (anyRange_iff _ _ _).mpr ⟨r, by omega, by omega, by simp [h]⟩
      rw [no_uncovered_0] at hex; contradiction
    · by_cases h2 : r < 420
      · have hex : anyRange 210 210 (fun j => !(mod840Check j)) = true :=
          (anyRange_iff _ _ _).mpr ⟨r, by omega, by omega, by simp [h]⟩
        rw [no_uncovered_210] at hex; contradiction
      · by_cases h3 : r < 630
        · have hex : anyRange 420 210 (fun j => !(mod840Check j)) = true :=
            (anyRange_iff _ _ _).mpr ⟨r, by omega, by omega, by simp [h]⟩
          rw [no_uncovered_420] at hex; contradiction
        · have hex : anyRange 630 210 (fun j => !(mod840Check j)) = true :=
            (anyRange_iff _ _ _).mpr ⟨r, by omega, by omega, by simp [h]⟩
          rw [no_uncovered_630] at hex; contradiction

theorem es_of_not_hard_prime (p : Nat) (hp : IsPrime p) (hnh : ¬ IsHardMod840 p) : ES p := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hchk := mod840Check_of_lt (p % 840) (Nat.mod_lt p (by decide))
  unfold mod840Check at hchk
  rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 3 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 7 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 4 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 8 ∣ 840),
      Nat.mod_mod_of_dvd p (by decide : 15 ∣ 840)] at hchk
  simp only [Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with (((((((((((((((((hp2 | hp3_0) | hp5_0) | hp7_0) | hp4) | hp8) | hp3) |
      hp15_7) | hp15_13) | hp7_3) | hp7_5) | hp7_6) | hr1) | hr121) | hr169) | hr289) | hr361) | hr529)
  · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
    · omega
    · subst h; exact ⟨1, 2, 2, by decide, by decide, by decide, by decide⟩
  · rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h
    · omega
    · subst h; exact ⟨1, 6, 6, by decide, by decide, by decide, by decide⟩
  · rcases hp.2 5 ⟨p / 5, by omega⟩ with h | h
    · omega
    · subst h; exact ⟨2, 5, 10, by decide, by decide, by decide, by decide⟩
  · rcases hp.2 7 ⟨p / 7, by omega⟩ with h | h
    · omega
    · subst h; exact ⟨2, 28, 28, by decide, by decide, by decide, by decide⟩
  · let m := p / 4 + 1
    have hm_pos : 0 < m := by omega
    have hm4 : 4 * m = p + 1 := by omega
    refine ⟨m, 2 * p * m, 2 * p * m, hm_pos,
      Nat.mul_pos (by omega) hm_pos, Nat.mul_pos (by omega) hm_pos, ?_⟩
    have hl : 4 * m * (2 * p * m) * (2 * p * m) = (4 * m) * (2 * 2 * p * p * m * m) := by ac_rfl
    have hr : p * (m * (2 * p * m) + m * (2 * p * m) + (2 * p * m) * (2 * p * m)) =
        (1 + p) * (2 * 2 * p * p * m * m) := by
      have hsub : m * (2 * p * m) + m * (2 * p * m) = 2 * 2 * p * m * m := by
        have h1 : m * (2 * p * m) + m * (2 * p * m) = 2 * (m * (2 * p * m)) := by omega
        rw [h1]; ac_rfl
      rw [hsub]; simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    rw [hl, hr, hm4, Nat.add_comm 1 p]
  · let m := p / 8 + 1
    have hm_pos : 0 < m := by omega
    have hm8 : 4 * 2 * m = p + 3 := by omega
    refine ⟨2 * m, p * m, 2 * p * m, by omega,
      Nat.mul_pos hp0 hm_pos, Nat.mul_pos (by omega) hm_pos, ?_⟩
    have hl : 4 * (2 * m) * (p * m) * (2 * p * m) = (4 * 2 * m) * (2 * p * p * m * m) := by ac_rfl
    have hr : p * ((2 * m) * (p * m) + (2 * m) * (2 * p * m) + (p * m) * (2 * p * m)) =
        (p + 3) * (2 * p * p * m * m) := by
      have h12 : (2 * m) * (p * m) + (2 * m) * (2 * p * m) = 3 * (2 * p * m * m) := by
        have ha : (2 * m) * (p * m) = 1 * (2 * p * m * m) := by simp only [Nat.one_mul]; ac_rfl
        have hb : (2 * m) * (2 * p * m) = 2 * (2 * p * m * m) := by ac_rfl
        rw [ha, hb, ← Nat.add_mul]
      rw [h12]; simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    rw [hl, hr, hm8]
  · exact es_of_dahan_witness p 1 1 3 ((p + 1) / 3) 1 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 2 1 15 ((2 * p + 1) / 15) 2 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 2 15 ((p + 2) / 15) 2 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 2 1 7 ((2 * p + 1) / 7) 1 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 2 7 ((p + 2) / 7) 1 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 1 7 ((p + 1) / 7) 2 hp0 (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact absurd (Or.inl hr1) hnh
  · exact absurd (Or.inr (Or.inl hr121)) hnh
  · exact absurd (Or.inr (Or.inr (Or.inl hr169))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hr289)))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr361))))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr529))))) hnh

/-- Theorem 1: Self-contained reduction `∀ n >= 2, ES n <-> ∀ hard prime p, ES p` in pure `Init`. -/
theorem es_all_iff_hard_primes_init :
    (∀ n : Nat, 2 ≤ n → ES n) ↔ (∀ p : Nat, IsPrime p → IsHardMod840 p → ES p) := by
  constructor
  · intro hall p hp _; exact hall p hp.1
  · intro hhard n hn
    rcases exists_prime_factor_of_ge_two n hn with ⟨p, hp, m, hm_eq⟩
    have hm_pos : 0 < m := by
      by_cases h0 : m = 0
      · rw [h0, Nat.mul_zero] at hm_eq; omega
      · omega
    have hesp : ES p := by
      by_cases hh : IsHardMod840 p
      · exact hhard p hp hh
      · exact es_of_not_hard_prime p hp hh
    rw [hm_eq]; exact es_mul_right p m hesp hm_pos

/-- Theorem 3a: Every integer `n > 0` with `n % 11 ∈ {7, 8, 10}` satisfies `ES n` via witness `11` (`a * u <= 3`). -/
theorem es_of_mod11_seven_eight_ten (n : Nat) (hn : 0 < n)
    (h11 : n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) : ES n := by
  rcases h11 with h7 | h8 | h10
  · exact es_of_dahan_witness n 3 1 11 ((3 * n + 1) / 11) 1 hn
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness n 1 3 11 ((n + 3) / 11) 1 hn
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness n 1 1 11 ((n + 1) / 11) 3 hn
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)

/-- Theorem 3b: Refined reduction excluding the 3 solved mod-11 classes `{7, 8, 10}`. -/
theorem es_all_iff_hard_mod840_and_mod11 :
    (∀ n : Nat, 2 ≤ n → ES n) ↔
      (∀ p : Nat, IsPrime p → IsHardMod840 p → p % 11 ≠ 7 → p % 11 ≠ 8 → p % 11 ≠ 10 → ES p) := by
  rw [es_all_iff_hard_primes_init]
  constructor
  · intro h p hp hh _ _ _; exact h p hp hh
  · intro h p hp hh
    have hp0 : 0 < p := by have := hp.1; omega
    by_cases h7 : p % 11 = 7
    · exact es_of_mod11_seven_eight_ten p hp0 (Or.inl h7)
    · by_cases h8 : p % 11 = 8
      · exact es_of_mod11_seven_eight_ten p hp0 (Or.inr (Or.inl h8))
      · by_cases h10 : p % 11 = 10
        · exact es_of_mod11_seven_eight_ten p hp0 (Or.inr (Or.inr h10))
        · exact h p hp hh h7 h8 h10

/-! ### Unconditional Existence of Least Odd Prime Non-Residue `ell(p) < p` for `p ≡ 1 (mod 8)` -/

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · have hg : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp_eq
      · exact h1
      · exfalso
        have : p ∣ a := by rw [← hp_eq]; exact Nat.gcd_dvd_right p a
        exact hpa this
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hg hdvd)

theorem countLt_congr (n : Nat) (P Q : Nat → Bool) (h : ∀ x < n, P x = Q x) :
    countLt n P = countLt n Q := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [countLt]
    rw [ih (fun x hx => h x (by omega)), h n' (by omega)]

theorem countLt_false (n : Nat) : countLt n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n' ih => simp [countLt, ih]

theorem countLt_le_self (n : Nat) (P : Nat → Bool) : countLt n P ≤ n := by
  induction n with
  | zero => simp [countLt]
  | succ n' ih =>
    simp only [countLt]
    cases P n' <;> simp <;> omega

theorem countLt_point_flip (n x0 : Nat) (P Q : Nat → Bool)
    (hx0 : x0 < n) (hP0 : P x0 = false) (hQ0 : Q x0 = true)
    (hrest : ∀ x < n, x ≠ x0 → Q x = P x) :
    countLt n Q = countLt n P + 1 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [countLt]
    by_cases heq : x0 = n'
    · have hcg : countLt n' Q = countLt n' P :=
        countLt_congr n' Q P (fun x hx => hrest x (by omega) (by omega))
      rw [hcg, ← heq, hQ0, hP0]; simp
    · have hrec := ih (by omega) (fun x hx hne => hrest x (by omega) hne)
      have hn' : Q n' = P n' := hrest n' (by omega) (by omega)
      rw [hrec, hn']; omega

theorem countLt_image_of_inj (N m : Nat) (g : Nat → Nat)
    (hbnd : ∀ j < m, g j < N)
    (hinj : ∀ i < m, ∀ j < m, g i = g j → i = j) :
    countLt N (fun y => anyLt m (fun j => g j == y)) = m := by
  induction m with
  | zero =>
    have hcg : countLt N (fun y => anyLt 0 (fun j => g j == y)) = countLt N (fun _ => false) :=
      countLt_congr N _ _ (fun _ _ => rfl)
    rw [hcg, countLt_false]
  | succ m' ih =>
    have hprev := ih (fun j hj => hbnd j (by omega))
      (fun i hi j hj heq => hinj i (by omega) j (by omega) heq)
    have hgm_lt : g m' < N := hbnd m' (by omega)
    have hP0 : anyLt m' (fun j => g j == g m') = false := by
      cases h : anyLt m' (fun j => g j == g m') with
      | false => rfl
      | true =>
        rw [anyLt_iff] at h
        rcases h with ⟨j, hj, hbeq⟩
        rw [beq_iff_eq] at hbeq
        have := hinj j (by omega) m' (by omega) hbeq; omega
    have hQ0 : anyLt (m' + 1) (fun j => g j == g m') = true := by simp [anyLt]
    have hflip := countLt_point_flip N (g m')
      (fun y => anyLt m' (fun j => g j == y))
      (fun y => anyLt (m' + 1) (fun j => g j == y))
      hgm_lt hP0 hQ0
      (by
        intro y _ hyne
        simp only [anyLt]
        have hgm_ne : (g m' == y) = false := by
          cases hb : (g m' == y) with
          | false => rfl
          | true => rw [beq_iff_eq] at hb; exact absurd hb.symm hyne
        rw [hgm_ne, Bool.or_false])
    rw [hflip, hprev]

theorem exists_diff_of_countLt_lt (n : Nat) (P Q : Nat → Bool)
    (hlt : countLt n P < countLt n Q) :
    ∃ x < n, Q x = true ∧ P x = false := by
  induction n with
  | zero => simp [countLt] at hlt
  | succ n' ih =>
    simp only [countLt] at hlt
    by_cases hlast : Q n' = true ∧ P n' = false
    · exact ⟨n', by omega, hlast⟩
    · have hle_step : (if Q n' then 1 else 0) ≤ (if P n' then 1 else 0) := by
        cases hq : Q n' <;> cases hp : P n' <;> simp_all
      rcases ih (by omega) with ⟨x, hx, hqx, hpx⟩
      exact ⟨x, by omega, hqx, hpx⟩

theorem countLt_trichotomy (n : Nat) (P : Nat → Bool) (f : Nat → Nat) :
    countLt n P =
      countLt n (fun x => P x && decide (x < f x)) +
      countLt n (fun x => P x && decide (f x < x)) +
      countLt n (fun x => P x && decide (f x = x)) := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [countLt]
    rw [ih]
    by_cases hp : P n' = true
    · by_cases hlt : n' < f n'
      · have hgt : ¬ (f n' < n') := by omega
        have heq : ¬ (f n' = n') := by omega
        simp [hp, hlt, hgt, heq]; omega
      · by_cases hgt : f n' < n'
        · have heq : ¬ (f n' = n') := by omega
          simp [hp, hlt, hgt, heq]; omega
        · have heq : f n' = n' := by omega
          simp [hp, heq]; omega
    · have hpf : P n' = false := by cases h : P n' <;> simp_all
      simp [hpf]

theorem countLt_involution_halves_eq (n : Nat) (P : Nat → Bool) (inv : Nat → Nat)
    (hbnd : ∀ x < n, P x = true → inv x < n)
    (hclosed : ∀ x < n, P x = true → P (inv x) = true)
    (hinv : ∀ x < n, P x = true → inv (inv x) = x) :
    countLt n (fun x => P x && decide (x < inv x)) =
    countLt n (fun x => P x && decide (inv x < x)) := by
  have hcut : ∀ k ≤ n,
      countLt n (fun x => (P x && decide (x < inv x)) && decide (x < k)) =
      countLt n (fun z => (P z && decide (inv z < z)) && decide (inv z < k)) := by
    intro k hkn
    induction k with
    | zero =>
      have h1 : countLt n (fun x => (P x && decide (x < inv x)) && decide (x < 0)) =
          countLt n (fun _ => false) := countLt_congr n _ _ (fun _ _ => by simp)
      have h2 : countLt n (fun z => (P z && decide (inv z < z)) && decide (inv z < 0)) =
          countLt n (fun _ => false) := countLt_congr n _ _ (fun _ _ => by simp)
      rw [h1, h2]
    | succ k' ih =>
      have hprev := ih (by omega)
      have hklt : k' < n := by omega
      by_cases hact : P k' = true ∧ k' < inv k'
      · rcases hact with ⟨hPk, hk_inv⟩
        have hinv_lt : inv k' < n := hbnd k' hklt hPk
        have hP_inv : P (inv k') = true := hclosed k' hklt hPk
        have hinv_inv : inv (inv k') = k' := hinv k' hklt hPk
        have hL_flip := countLt_point_flip n k'
          (fun x => (P x && decide (x < inv x)) && decide (x < k'))
          (fun x => (P x && decide (x < inv x)) && decide (x < k' + 1))
          hklt (by simp) (by simp [hPk, hk_inv])
          (by
            intro x _ hxne
            have hiff : decide (x < k' + 1) = decide (x < k') := by
              by_cases h1 : x < k'
              · have h2 : x < k' + 1 := by omega
                simp [h1, h2]
              · have h2 : ¬ (x < k' + 1) := by omega
                simp [h1, h2]
            rw [hiff])
        have hR_flip := countLt_point_flip n (inv k')
          (fun z => (P z && decide (inv z < z)) && decide (inv z < k'))
          (fun z => (P z && decide (inv z < z)) && decide (inv z < k' + 1))
          hinv_lt (by simp [hinv_inv]) (by simp [hP_inv, hinv_inv, hk_inv])
          (by
            intro z hzn hzne
            by_cases hPz : P z = true
            · have hne_k : inv z ≠ k' := by
                intro heq; have := hinv z hzn hPz; rw [heq] at this; exact hzne this.symm
              have hiff : decide (inv z < k' + 1) = decide (inv z < k') := by
                by_cases h1 : inv z < k'
                · have h2 : inv z < k' + 1 := by omega
                  simp [h1, h2]
                · have h2 : ¬ (inv z < k' + 1) := by omega
                  simp [h1, h2]
              rw [hiff]
            · cases hpz : P z <;> simp_all)
        rw [hL_flip, hR_flip, hprev]
      · have hL_eq : countLt n (fun x => (P x && decide (x < inv x)) && decide (x < k' + 1)) =
            countLt n (fun x => (P x && decide (x < inv x)) && decide (x < k')) := by
          apply countLt_congr
          intro x _
          by_cases hxk : x = k'
          · subst hxk; cases hpk : P x <;> by_cases hlt2 : x < inv x <;> simp_all
          · have hiff : decide (x < k' + 1) = decide (x < k') := by
              by_cases h1 : x < k'
              · have h2 : x < k' + 1 := by omega
                simp [h1, h2]
              · have h2 : ¬ (x < k' + 1) := by omega
                simp [h1, h2]
            rw [hiff]
        have hR_eq : countLt n (fun z => (P z && decide (inv z < z)) && decide (inv z < k' + 1)) =
            countLt n (fun z => (P z && decide (inv z < z)) && decide (inv z < k')) := by
          apply countLt_congr
          intro z hzn
          by_cases hPz : P z = true
          · by_cases hinv_eq : inv z = k'
            · by_cases hltz : inv z < z
              · exfalso
                have hzz : inv k' = z := by rw [← hinv_eq]; exact hinv z hzn hPz
                have hPk : P k' = true := by rw [← hinv_eq]; exact hclosed z hzn hPz
                rw [hinv_eq, ← hzz] at hltz; exact hact ⟨hPk, hltz⟩
              · simp [hltz]
            · have hiff : decide (inv z < k' + 1) = decide (inv z < k') := by
                by_cases h1 : inv z < k'
                · have h2 : inv z < k' + 1 := by omega
                  simp [h1, h2]
                · have h2 : ¬ (inv z < k' + 1) := by omega
                  simp [h1, h2]
              rw [hiff]
          · cases hpz : P z <;> simp_all
        rw [hL_eq, hR_eq, hprev]
  have hmain := hcut n (Nat.le_refl n)
  have hL_clean : countLt n (fun x => (P x && decide (x < inv x)) && decide (x < n)) =
      countLt n (fun x => P x && decide (x < inv x)) :=
    countLt_congr n _ _ (fun x hx => by simp [hx])
  have hR_clean : countLt n (fun z => (P z && decide (inv z < z)) && decide (inv z < n)) =
      countLt n (fun z => P z && decide (inv z < z)) := by
    apply countLt_congr
    intro z hz
    by_cases hPz : P z = true
    · have hiz : inv z < n := hbnd z hz hPz
      simp [hPz, hiz]
    · cases hpz : P z <;> simp_all
  rw [← hL_clean, ← hR_clean, hmain]

theorem involution_even_forces_second_fixed
    (p : Nat) (P : Nat → Bool) (inv : Nat → Nat)
    (hp3 : 3 ≤ p) (heven : countLt p P % 2 = 0)
    (hP1 : P 1 = true) (hinv1 : inv 1 = 1)
    (hbnd : ∀ x < p, P x = true → inv x < p)
    (hclosed : ∀ x < p, P x = true → P (inv x) = true)
    (hinv : ∀ x < p, P x = true → inv (inv x) = x)
    (hfix : ∀ x < p, P x = true → inv x = x → x = 1 ∨ x = p - 1) :
    P (p - 1) = true := by
  have htri := countLt_trichotomy p P inv
  have hhalves := countLt_involution_halves_eq p P inv hbnd hclosed hinv
  cases hp_last : P (p - 1) with
  | true => rfl
  | false =>
    have hfix_one : countLt p (fun x => P x && decide (inv x = x)) = 1 := by
      have hflip := countLt_point_flip p 1 (fun _ => false) (fun x => P x && decide (inv x = x))
        (by omega) rfl (by simp [hP1, hinv1])
        (by
          intro x hxp hxne
          by_cases hPx : P x = true
          · by_cases hfx : inv x = x
            · rcases hfix x hxp hPx hfx with rfl | rfl
              · exact absurd rfl hxne
              · rw [hp_last] at hPx; contradiction
            · simp [hfx]
          · cases hpx : P x <;> simp_all)
      rw [hflip, countLt_false]
    omega

def findLt (n : Nat) (P : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => if P n' then n' else findLt n' P

theorem findLt_spec (n : Nat) (P : Nat → Bool) (h : anyLt n P = true) :
    findLt n P < n ∧ P (findLt n P) = true := by
  induction n with
  | zero => simp [anyLt] at h
  | succ n' ih =>
    simp only [findLt]
    split
    · next hpn => exact ⟨by omega, hpn⟩
    · next hnpn =>
      simp only [anyLt, Bool.or_eq_true] at h
      rcases h with hprev | hpn
      · rcases ih hprev with ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
      · exact absurd hpn hnpn

def modInv (p a : Nat) : Nat :=
  findLt p (fun b => decide (0 < b) && ((a * b) % p == 1))

theorem countLt_pos_of_gt_one (p : Nat) :
    countLt p (fun y => decide (0 < y)) = p - 1 := by
  induction p with
  | zero => rfl
  | succ p' ih =>
    cases p' with
    | zero => rfl
    | succ m =>
      rw [countLt, ih]
      have hpos : decide (0 < m + 1) = true := decide_eq_true (Nat.zero_lt_succ m)
      simp only [hpos, ↓reduceIte]; omega

theorem modInv_spec (p a : Nat) (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    0 < modInv p a ∧ modInv p a < p ∧ (a * modInv p a) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  let g := fun j : Nat => (a * (j + 1)) % p
  have hbnd : ∀ j < p - 1, g j < p := fun _ _ => Nat.mod_lt _ (by omega)
  have hinj : ∀ i < p - 1, ∀ j < p - 1, g i = g j → i = j := by
    intro i hi j hj heq
    by_cases hle : i ≤ j
    · by_cases hij : i = j
      · exact hij
      · exfalso
        have hdvd_raw := dvd_sub_of_mod_eq (Nat.mul_le_mul_left a (by omega : i + 1 ≤ j + 1)) heq
        have hsub : a * (j + 1) - a * (i + 1) = a * (j - i) := by
          rw [← Nat.mul_sub_left_distrib]
          have : (j + 1) - (i + 1) = j - i := by omega
          rw [this]
        rw [hsub] at hdvd_raw
        rcases prime_dvd_mul hp hdvd_raw with hpa | hpdiff
        · have := Nat.le_of_dvd ha0 hpa; omega
        · have := Nat.le_of_dvd (by omega : 0 < j - i) hpdiff; omega
    · exfalso
      have hdvd_raw := dvd_sub_of_mod_eq (Nat.mul_le_mul_left a (by omega : j + 1 ≤ i + 1)) heq.symm
      have hsub : a * (i + 1) - a * (j + 1) = a * (i - j) := by
        rw [← Nat.mul_sub_left_distrib]
        have : (i + 1) - (j + 1) = i - j := by omega
        rw [this]
      rw [hsub] at hdvd_raw
      rcases prime_dvd_mul hp hdvd_raw with hpa | hpdiff
      · have := Nat.le_of_dvd ha0 hpa; omega
      · have := Nat.le_of_dvd (by omega : 0 < i - j) hpdiff; omega
  have hg_pos : ∀ j < p - 1, 0 < g j := by
    intro j hj
    by_cases h0 : g j = 0
    · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpa | hpj
      · have := Nat.le_of_dvd ha0 hpa; omega
      · have := Nat.le_of_dvd (by omega : 0 < j + 1) hpj; omega
    · omega
  have himg_cnt := countLt_image_of_inj p (p - 1) g hbnd hinj
  have hone_in : anyLt (p - 1) (fun j => g j == 1) = true := by
    cases h1 : anyLt (p - 1) (fun j => g j == 1) with
    | true => rfl
    | false =>
      exfalso
      have hle_sub : ∀ n ≤ p,
          countLt n (fun y => anyLt (p - 1) (fun j => g j == y)) ≤
          countLt n (fun y => decide (0 < y) && decide (y ≠ 1)) := by
        intro n _
        induction n with
        | zero => simp [countLt]
        | succ n' ih =>
          simp only [countLt]
          have hprev := ih (by omega)
          by_cases him : anyLt (p - 1) (fun j => g j == n') = true
          · have hne1 : n' ≠ 1 := by intro heq; subst heq; rw [h1] at him; contradiction
            have him' := him; rw [anyLt_iff] at him'
            rcases him' with ⟨j, hj, hbeq⟩; rw [beq_iff_eq] at hbeq
            have hpos_n : 0 < n' := by rw [← hbeq]; exact hg_pos j hj
            simp only [him, hpos_n, ne_eq, hne1, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
            exact Nat.add_le_add_right hprev 1
          · have himf : anyLt (p - 1) (fun j => g j == n') = false := by
              cases hb : anyLt (p - 1) (fun j => g j == n') <;> simp_all
            simp only [himf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact Nat.le_trans hprev (Nat.le_add_right _ _)
      have hflip1 := countLt_point_flip p 1
        (fun y => decide (0 < y) && decide (y ≠ 1))
        (fun y => decide (0 < y))
        (by omega) (by simp) (by simp) (fun y _ hyne => by simp [hyne])
      have htot := countLt_pos_of_gt_one p
      have hbound := hle_sub p (Nat.le_refl p)
      omega
  rw [anyLt_iff] at hone_in
  rcases hone_in with ⟨j, hj, hbeq⟩; rw [beq_iff_eq] at hbeq
  have hex : anyLt p (fun b => decide (0 < b) && ((a * b) % p == 1)) = true := by
    rw [anyLt_iff]; refine ⟨j + 1, by omega, ?_⟩; dsimp only [g] at hbeq; simp [hbeq]
  rcases findLt_spec p _ hex with ⟨hlt, hprop⟩
  unfold modInv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hprop
  exact ⟨hprop.1, hlt, hprop.2⟩

theorem mod_mul_cancel_left (p b x y : Nat) (hp : IsPrime p) (hb0 : 0 < b) (hbp : b < p)
    (hxp : x < p) (hyp : y < p) (hmod : (b * x) % p = (b * y) % p) : x = y := by
  by_cases hle : x ≤ y
  · by_cases heq : x = y
    · exact heq
    · exfalso
      have hdvd := dvd_sub_of_mod_eq (Nat.mul_le_mul_left b hle) hmod
      rw [← Nat.mul_sub_left_distrib] at hdvd
      rcases prime_dvd_mul hp hdvd with hpb | hpdiff
      · have := Nat.le_of_dvd hb0 hpb; omega
      · have := Nat.le_of_dvd (by omega : 0 < y - x) hpdiff; omega
  · exfalso
    have hdvd := dvd_sub_of_mod_eq (Nat.mul_le_mul_left b (by omega)) hmod.symm
    rw [← Nat.mul_sub_left_distrib] at hdvd
    rcases prime_dvd_mul hp hdvd with hpb | hpdiff
    · have := Nat.le_of_dvd hb0 hpb; omega
    · have := Nat.le_of_dvd (by omega : 0 < x - y) hpdiff; omega

theorem modInv_involutive (p a : Nat) (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    modInv p (modInv p a) = a := by
  rcases modInv_spec p a hp ha0 hap with ⟨hb0, hbp, hab⟩
  rcases modInv_spec p (modInv p a) hp hb0 hbp with ⟨_, hcp, hbc⟩
  have hba : (modInv p a * a) % p = 1 := by rw [Nat.mul_comm]; exact hab
  exact mod_mul_cancel_left p (modInv p a) (modInv p (modInv p a)) a hp hb0 hbp hcp hap (hbc.trans hba.symm)

theorem modInv_fixed_iff (p a : Nat) (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p)
    (hfix : modInv p a = a) : a = 1 ∨ a = p - 1 := by
  rcases modInv_spec p a hp ha0 hap with ⟨_, _, hab⟩
  rw [hfix] at hab
  have hdvd : p ∣ (a - 1) * (a + 1) := by
    have hmul : (a - 1) * (a + 1) = a * a - 1 := by
      cases a with
      | zero => omega
      | succ a' => simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]; omega
    rw [hmul]
    have h1mod : 1 % p = (a * a) % p := by rw [hab, Nat.mod_eq_of_lt hp.1]
    exact dvd_sub_of_mod_eq (Nat.mul_pos ha0 ha0) h1mod
  rcases prime_dvd_mul hp hdvd with hm1 | hp1
  · by_cases ha1 : a = 1
    · exact Or.inl ha1
    · exfalso; have := Nat.le_of_dvd (by omega : 0 < a - 1) hm1; omega
  · rcases hp1 with ⟨q, hq⟩
    have hq1 : q = 1 := by
      cases q with
      | zero => simp at hq
      | succ q' =>
        cases q' with
        | zero => rfl
        | succ q'' =>
          have hge2 : p * 2 ≤ p * (q'' + 1 + 1) := Nat.mul_le_mul_left p (by omega)
          omega
    rw [hq1, Nat.mul_one] at hq
    exact Or.inr (by omega)

theorem diff_sq_identity (a b : Nat) (hab : a ≤ b) : b * b - a * a = (b - a) * (b + a) := by
  let d := b - a
  have hb_eq : b = a + d := by omega
  have h1 : (a + d) * (a + d) = a * a + d * (a + b) := by
    rw [hb_eq]; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  rw [hb_eq, h1, ← hb_eq, Nat.add_sub_cancel_left, Nat.add_comm a b]

def isPosQRBool (p y : Nat) : Bool :=
  decide (0 < y) && anyLt p (fun r => decide (0 < r) && ((r * r) % p == y))

theorem isPosQRBool_iff_lower_half (p y : Nat) (hp : IsPrime p) (_hp_odd : p % 2 = 1) (hyp : y < p) :
    isPosQRBool p y = anyLt ((p - 1) / 2 + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) := by
  cases hy0 : decide (0 < y) with
  | false =>
    simp only [isPosQRBool, hy0, Bool.false_and]
    cases hr : anyLt ((p - 1) / 2 + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) with
    | false => rfl
    | true =>
      exfalso
      rw [anyLt_iff] at hr
      rcases hr with ⟨r, _, hand⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
      have hy_zero : y = 0 := by simp at hy0; exact hy0
      rw [hy_zero] at hand
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hand.2) with hpr | hpr <;>
        (have := Nat.le_of_dvd hand.1 hpr; omega)
  | true =>
    unfold isPosQRBool
    rw [hy0, Bool.true_and]
    cases hR : anyLt ((p - 1) / 2 + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) with
    | true =>
      rw [anyLt_iff] at hR ⊢
      rcases hR with ⟨r, hrlt, hand⟩; exact ⟨r, by omega, hand⟩
    | false =>
      cases hL : anyLt p (fun r => decide (0 < r) && ((r * r) % p == y)) with
      | false => rfl
      | true =>
        exfalso
        rw [anyLt_iff] at hL
        rcases hL with ⟨r, hrlt, hand⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
        let r' := if r ≤ (p - 1) / 2 then r else p - r
        have hr'_pos : 0 < r' := by dsimp only [r']; split <;> omega
        have hr'_lt : r' < (p - 1) / 2 + 1 := by dsimp only [r']; split <;> omega
        have hr'_sq : (r' * r') % p = y := by
          dsimp only [r']; split
          · exact hand.2
          · have hid : r * r = (p - r) * (p - r) + (r - (p - r)) * p := by
              have hsq := diff_sq_identity (p - r) r (by omega)
              have hsum : r + (p - r) = p := by omega
              have hle : (p - r) * (p - r) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
              rw [hsum] at hsq; omega
            rw [hid, Nat.add_mul_mod_self_right] at hand; exact hand.2
        have hmem : anyLt ((p - 1) / 2 + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) = true := by
          rw [anyLt_iff]; exact ⟨r', hr'_lt, by simp [hr'_pos, hr'_sq]⟩
        rw [hR] at hmem; contradiction

theorem isPosQRBool_iff_IsQR (p y : Nat) (_hp : IsPrime p) (hy0 : 0 < y) (hyp : y < p) :
    isPosQRBool p y = true ↔ IsQR p y := by
  unfold isPosQRBool IsQR
  rw [decide_eq_true hy0, Bool.true_and, anyLt_iff]
  constructor
  · rintro ⟨r, hrlt, hand⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
    exact ⟨r, hrlt, by rw [hand.2, Nat.mod_eq_of_lt hyp]⟩
  · rintro ⟨r, hrlt, hmod⟩
    have hr0 : 0 < r := by
      by_cases h0 : r = 0
      · subst h0; simp [Nat.mod_eq_of_lt hyp] at hmod; omega
      · omega
    rw [Nat.mod_eq_of_lt hyp] at hmod
    exact ⟨r, hrlt, by simp [hr0, hmod]⟩

theorem count_pos_qr_eq_half (p : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    countLt p (isPosQRBool p) = (p - 1) / 2 := by
  let h := (p - 1) / 2
  let g := fun j : Nat => ((j + 1) * (j + 1)) % p
  have hbnd : ∀ j < h, g j < p := fun _ _ => Nat.mod_lt _ (by have := hp.1; omega)
  have hinj : ∀ i < h, ∀ j < h, g i = g j → i = j := by
    intro i hi j hj heq
    by_cases hle : i ≤ j
    · by_cases hij : i = j
      · exact hij
      · exfalso
        have hdvd := dvd_sub_of_mod_eq (Nat.mul_le_mul (by omega : i + 1 ≤ j + 1) (by omega)) heq
        rw [diff_sq_identity (i + 1) (j + 1) (by omega)] at hdvd
        rcases prime_dvd_mul hp hdvd with hsub | hadd
        · have := Nat.le_of_dvd (by omega) hsub; omega
        · have := Nat.le_of_dvd (by omega) hadd; omega
    · exfalso
      have hdvd := dvd_sub_of_mod_eq (Nat.mul_le_mul (by omega : j + 1 ≤ i + 1) (by omega)) heq.symm
      rw [diff_sq_identity (j + 1) (i + 1) (by omega)] at hdvd
      rcases prime_dvd_mul hp hdvd with hsub | hadd
      · have := Nat.le_of_dvd (by omega) hsub; omega
      · have := Nat.le_of_dvd (by omega) hadd; omega
  have himg := countLt_image_of_inj p h g hbnd hinj
  have hcg : countLt p (isPosQRBool p) = countLt p (fun y => anyLt h (fun j => g j == y)) := by
    apply countLt_congr
    intro y hyp
    rw [isPosQRBool_iff_lower_half p y hp hp_odd hyp]
    cases hL : anyLt (h + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) with
    | false =>
      cases hR : anyLt h (fun j => g j == y) with
      | false => rfl
      | true =>
        exfalso; rw [anyLt_iff] at hR; rcases hR with ⟨j, hj, hbeq⟩
        have hmem : anyLt (h + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) = true := by
          rw [anyLt_iff]; exact ⟨j + 1, by omega, by simp [g] at hbeq; simp [hbeq]⟩
        rw [hL] at hmem; contradiction
    | true =>
      symm; rw [anyLt_iff] at hL ⊢; rcases hL with ⟨r, hrlt, hand⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
      refine ⟨r - 1, by omega, ?_⟩
      have hr1 : r - 1 + 1 = r := by omega
      simp [g, hr1, hand.2]
  rw [hcg, himg]

theorem modInv_preserves_qr (p y : Nat) (hp : IsPrime p) (hyp : y < p)
    (hy : isPosQRBool p y = true) : isPosQRBool p (modInv p y) = true := by
  have hy0 : 0 < y := by unfold isPosQRBool at hy; simp at hy; exact hy.1
  rcases (isPosQRBool_iff_IsQR p y hp hy0 hyp).mp hy with ⟨r, hrlt, hrsq⟩
  have hr0 : 0 < r := by
    by_cases h0 : r = 0
    · subst h0; simp [Nat.mod_eq_of_lt hyp] at hrsq; omega
    · omega
  rcases modInv_spec p y hp hy0 hyp with ⟨hinv0, hinvp, hyinv⟩
  rcases modInv_spec p r hp hr0 hrlt with ⟨_, hsp, hrs⟩
  let s := modInv p r
  rw [isPosQRBool_iff_IsQR p (modInv p y) hp hinv0 hinvp]
  refine ⟨s, hsp, ?_⟩
  rw [Nat.mod_eq_of_lt hyp] at hrsq
  have hprod : (y * ((s * s) % p)) % p = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hrsq]
    have hmod_pull : ((r * r) % p * (s * s)) % p = ((r * r) * (s * s)) % p := by
      rw [Nat.mul_mod ((r * r) % p), Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod_pull]
    have h2 : (r * r) * (s * s) = (r * s) * (r * s) := by ac_rfl
    rw [h2, Nat.mul_mod, hrs, Nat.one_mul, Nat.mod_eq_of_lt hp.1]
  have heq := mod_mul_cancel_left p y ((s * s) % p) (modInv p y) hp hy0 hyp
    (Nat.mod_lt _ (by have := hp.1; omega)) hinvp (hprod.trans hyinv.symm)
  rw [heq, Nat.mod_eq_of_lt hinvp]

theorem modInv_one (p : Nat) (hp : IsPrime p) : modInv p 1 = 1 := by
  rcases modInv_spec p 1 hp (by decide) hp.1 with ⟨_, hbp, h1b⟩
  rw [Nat.one_mul, Nat.mod_eq_of_lt hbp] at h1b; exact h1b

theorem prime_mod4_one_neg_one_is_qr (p : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) :
    IsQR p (p - 1) := by
  have hp5 : 5 ≤ p := by have := hp.1; omega
  have hcnt := count_pos_qr_eq_half p hp (by omega)
  have hP1 : isPosQRBool p 1 = true := by
    rw [isPosQRBool_iff_IsQR p 1 hp (by decide) (by omega)]
    exact ⟨1, by omega, by simp⟩
  have hlast := involution_even_forces_second_fixed p (isPosQRBool p) (modInv p)
    (by omega) (by omega) hP1 (modInv_one p hp)
    (fun x hxp hPx => by
      have hx0 : 0 < x := by unfold isPosQRBool at hPx; simp at hPx; exact hPx.1
      exact (modInv_spec p x hp hx0 hxp).2.1)
    (fun x hxp hPx => modInv_preserves_qr p x hp hxp hPx)
    (fun x hxp hPx => by
      have hx0 : 0 < x := by unfold isPosQRBool at hPx; simp at hPx; exact hPx.1
      exact modInv_involutive p x hp hx0 hxp)
    (fun x hxp hPx hfix => by
      have hx0 : 0 < x := by unfold isPosQRBool at hPx; simp at hPx; exact hPx.1
      exact modInv_fixed_iff p x hp hx0 hxp hfix)
  exact (isPosQRBool_iff_IsQR p (p - 1) hp (by omega) (by omega)).mp hlast

def isPosFourthBool (p w : Nat) : Bool :=
  decide (0 < w) && anyLt p (fun z => decide (0 < z) && ((z * z * z * z) % p == w))

theorem prime_mod8_one_fourth_root_neg_one (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1) :
    ∃ zeta : Nat, 0 < zeta ∧ zeta < p ∧ (zeta * zeta * zeta * zeta + 1) % p = 0 := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  rcases prime_mod4_one_neg_one_is_qr p hp (by omega) with ⟨im, _, him_sq⟩
  have hneg_closed : ∀ y < p, isPosQRBool p y = true → isPosQRBool p (p - y) = true := by
    intro y hyp hy
    have hy0 : 0 < y := by unfold isPosQRBool at hy; simp at hy; exact hy.1
    rcases (isPosQRBool_iff_IsQR p y hp hy0 hyp).mp hy with ⟨r, _, hrsq⟩
    rw [isPosQRBool_iff_IsQR p (p - y) hp (by omega) (by omega)]
    refine ⟨(im * r) % p, Nat.mod_lt _ (by omega), ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : (im * r) * (im * r) = (im * im) * (r * r) := by ac_rfl
    rw [hmul, Nat.mul_mod, him_sq, hrsq,
        Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.mod_eq_of_lt hyp, Nat.mod_eq_of_lt (by omega : p - y < p)]
    have hid : (p - 1) * y = (p - y) + (y - 1) * p := by
      have hy1 : (y - 1) + 1 = y := by omega
      have hp1 : (p - 1) + 1 = p := by omega
      have hsub : (p - 1) * (y - 1) + (y - 1) = (y - 1) * p := by
        calc (p - 1) * (y - 1) + (y - 1) = ((p - 1) + 1) * (y - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = p * (y - 1) := by rw [hp1]
          _ = (y - 1) * p := Nat.mul_comm _ _
      have hmul_y : (p - 1) * y = (p - 1) * (y - 1) + (p - 1) := by
        calc (p - 1) * y = (p - 1) * ((y - 1) + 1) := by rw [hy1]
          _ = (p - 1) * (y - 1) + (p - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  let neg := fun y : Nat => p - y
  have htri_neg := countLt_trichotomy p (isPosQRBool p) neg
  have hhalves_neg := countLt_involution_halves_eq p (isPosQRBool p) neg
    (fun y _ hy => by unfold isPosQRBool at hy; simp at hy; dsimp only [neg]; omega)
    hneg_closed
    (fun y hyp hy => by unfold isPosQRBool at hy; simp at hy; dsimp only [neg]; omega)
  have hfix_zero : countLt p (fun y => isPosQRBool p y && decide (neg y = y)) = 0 := by
    rw [← countLt_false p]; apply countLt_congr; intro y _
    have hne : ¬ (p - y = y) := by omega
    simp [neg, hne]
  have hcnt_qr := count_pos_qr_eq_half p hp (by omega)
  have hlower_qr_cnt : countLt p (fun y => isPosQRBool p y && decide (y < neg y)) = (p - 1) / 4 := by omega
  have hfourth_eq : ∀ k ≤ (p - 1) / 2 + 1,
      countLt p (fun w => anyLt k (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w))) =
      countLt k (fun y => isPosQRBool p y && decide (y < p - y)) := by
    intro k hk
    induction k with
    | zero =>
      have hcg : countLt p (fun w => anyLt 0 (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w))) =
          countLt p (fun _ => false) := countLt_congr p _ _ (fun _ _ => rfl)
      rw [hcg, countLt_false]; rfl
    | succ k' ih =>
      have hprev := ih (by omega)
      simp only [countLt]
      by_cases hact : (isPosQRBool p k' && decide (k' < p - k')) = true
      · simp only [hact, ↓reduceIte]; rw [← hprev]
        let w0 := (k' * k') % p
        have hno_earlier : anyLt k' (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w0)) = false := by
          cases he : anyLt k' (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w0)) with
          | false => rfl
          | true =>
            exfalso; rw [anyLt_iff] at he; rcases he with ⟨y, hylt, hand⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand hact
            have hy0 : 0 < y := by unfold isPosQRBool at hand; simp at hand; exact hand.1.1.1
            have hdvd := dvd_sub_of_mod_eq (Nat.mul_le_mul (by omega : y ≤ k') (by omega)) hand.2
            rw [diff_sq_identity y k' (by omega)] at hdvd
            rcases prime_dvd_mul hp hdvd with hsub | hadd
            · have := Nat.le_of_dvd (by omega) hsub; omega
            · have := Nat.le_of_dvd (by omega) hadd; omega
        apply countLt_point_flip p w0 _ _ (Nat.mod_lt _ (by omega)) hno_earlier
          (by simp [anyLt, hact, w0])
          (by
            intro w _ hwne; simp only [anyLt, hact, Bool.true_and]
            have hne_b : (w0 == w) = false := by
              cases hb : (w0 == w) with
              | false => rfl
              | true => rw [beq_iff_eq] at hb; exact absurd hb.symm hwne
            dsimp only [w0] at hne_b; simp [hne_b])
      · have hactf : (isPosQRBool p k' && decide (k' < p - k')) = false := by
          cases hb : (isPosQRBool p k' && decide (k' < p - k')) <;> simp_all
        simp only [hactf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← hprev]; apply countLt_congr; intro w _; simp [anyLt, hactf]
  have htrim : countLt ((p - 1) / 2 + 1) (fun y => isPosQRBool p y && decide (y < p - y)) =
      countLt p (fun y => isPosQRBool p y && decide (y < p - y)) := by
    let cut := (p - 1) / 2 + 1
    have haux : ∀ d : Nat, cut + d ≤ p →
        countLt (cut + d) (fun y => isPosQRBool p y && decide (y < p - y)) =
        countLt cut (fun y => isPosQRBool p y && decide (y < p - y)) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ih =>
        rw [Nat.add_succ]; simp only [countLt]
        have hgt : ¬ (cut + d' < p - (cut + d')) := by dsimp only [cut]; omega
        simp [hgt]; exact ih (by omega)
    have hpeq : cut + (p - cut) = p := by dsimp only [cut]; omega
    rw [← haux (p - cut) (by omega), hpeq]
  have hfourth_congr : countLt p (isPosFourthBool p) =
      countLt p (fun w => anyLt ((p - 1) / 2 + 1) (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w))) := by
    apply countLt_congr
    intro w _
    cases hL : isPosFourthBool p w with
    | false =>
      cases hR : anyLt ((p - 1) / 2 + 1) (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w)) with
      | false => rfl
      | true =>
        exfalso; rw [anyLt_iff] at hR; rcases hR with ⟨y, hylt, hand⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hand
        have hy0 : 0 < y := by unfold isPosQRBool at hand; simp at hand; exact hand.1.1.1
        rcases (isPosQRBool_iff_IsQR p y hp hy0 (by omega)).mp hand.1.1 with ⟨z, hzlt, hzsq⟩
        have hz0 : 0 < z := by
          by_cases h0 : z = 0
          · subst h0; simp [Nat.mod_eq_of_lt (by omega : y < p)] at hzsq; omega
          · omega
        have hw0 : 0 < w := by
          by_cases h0 : w = 0
          · subst h0; rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hand.2) with hpy | hpy <;>
              (have := Nat.le_of_dvd hy0 hpy; omega)
          · omega
        have h4 : (z * z * z * z) % p = w := by
          have hm : z * z * z * z = (z * z) * (z * z) := by ac_rfl
          rw [hm, Nat.mul_mod, hzsq, Nat.mod_eq_of_lt (by omega : y < p), hand.2]
        have htrue : isPosFourthBool p w = true := by
          unfold isPosFourthBool; rw [decide_eq_true hw0, Bool.true_and, anyLt_iff]
          exact ⟨z, hzlt, by simp [hz0, h4]⟩
        rw [hL] at htrue; contradiction
    | true =>
      symm; unfold isPosFourthBool at hL
      simp only [Bool.and_eq_true, decide_eq_true_eq, anyLt_iff, beq_iff_eq] at hL
      rcases hL with ⟨_, z, hzlt, hz0, hz4⟩
      let y1 := (z * z) % p
      have hy1_lt : y1 < p := Nat.mod_lt _ (by omega)
      have hy1_pos : 0 < y1 := by
        by_cases h0 : y1 = 0
        · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpz | hpz <;>
            (have := Nat.le_of_dvd hz0 hpz; omega)
        · omega
      have hy1_qr : isPosQRBool p y1 = true := by
        rw [isPosQRBool_iff_IsQR p y1 hp hy1_pos hy1_lt]
        exact ⟨z, hzlt, by simp [y1, Nat.mod_eq_of_lt hy1_lt]⟩
      let y := if y1 < p - y1 then y1 else p - y1
      have hy_lt_half : y < (p - 1) / 2 + 1 := by dsimp only [y]; split <;> omega
      have hy_qr : isPosQRBool p y = true := by
        dsimp only [y]; split
        · exact hy1_qr
        · exact hneg_closed y1 hy1_lt hy1_qr
      have hy_half : y < p - y := by dsimp only [y]; split <;> omega
      have hy_sq : (y * y) % p = w := by
        have hy1_sq : (y1 * y1) % p = w := by
          dsimp only [y1]; rw [← Nat.mul_mod]
          have hm : (z * z) * (z * z) = z * z * z * z := by ac_rfl
          rw [hm, hz4]
        dsimp only [y]; split
        · exact hy1_sq
        · have hid : y1 * y1 = (p - y1) * (p - y1) + (y1 - (p - y1)) * p := by
            have hsq := diff_sq_identity (p - y1) y1 (by omega)
            have hsum : y1 + (p - y1) = p := by omega
            have hle : (p - y1) * (p - y1) ≤ y1 * y1 := Nat.mul_le_mul (by omega) (by omega)
            rw [hsum] at hsq; omega
          rw [hid, Nat.add_mul_mod_self_right] at hy1_sq; exact hy1_sq
      rw [anyLt_iff]; exact ⟨y, hy_lt_half, by simp [hy_qr, hy_half, hy_sq]⟩
  have hcnt_fourth : countLt p (isPosFourthBool p) = (p - 1) / 4 := by
    rw [hfourth_congr, hfourth_eq ((p - 1) / 2 + 1) (Nat.le_refl _), htrim]; exact hlower_qr_cnt
  have hF1 : isPosFourthBool p 1 = true := by
    unfold isPosFourthBool; rw [decide_eq_true (by decide), Bool.true_and, anyLt_iff]
    exact ⟨1, by omega, by simp [Nat.mod_eq_of_lt (by omega : 1 < p)]⟩
  have hinv_fourth : ∀ w < p, isPosFourthBool p w = true → isPosFourthBool p (modInv p w) = true := by
    intro w hwp hw
    unfold isPosFourthBool at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, anyLt_iff, beq_iff_eq] at hw
    rcases hw with ⟨hw0, z, hzlt, hz0, hz4⟩
    rcases modInv_spec p w hp hw0 hwp with ⟨hiw0, hiwp, hwinv⟩
    rcases modInv_spec p z hp hz0 hzlt with ⟨hiz0, hizp, hzinv⟩
    let s := modInv p z
    have hs4 : (w * ((s * s * s * s) % p)) % p = 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hz4]
      have hpull : ((z * z * z * z) % p * (s * s * s * s)) % p = ((z * z * z * z) * (s * s * s * s)) % p := by
        rw [Nat.mul_mod ((z * z * z * z) % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hpull]
      have hm : (z * z * z * z) * (s * s * s * s) = ((z * s) * (z * s)) * ((z * s) * (z * s)) := by ac_rfl
      rw [hm, Nat.mul_mod, Nat.mul_mod (z * s), hzinv]
      simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hu_eq := mod_mul_cancel_left p w ((s * s * s * s) % p) (modInv p w) hp hw0 hwp
      (Nat.mod_lt _ (by omega)) hiwp (hs4.trans hwinv.symm)
    unfold isPosFourthBool; rw [decide_eq_true hiw0, Bool.true_and, anyLt_iff]
    exact ⟨s, hizp, by dsimp only [s] at hu_eq ⊢; simp [hiz0, hu_eq]⟩
  have hlast4 := involution_even_forces_second_fixed p (isPosFourthBool p) (modInv p)
    (by omega) (by omega) hF1 (modInv_one p hp)
    (fun w hwp hw => by
      have hw0 : 0 < w := by unfold isPosFourthBool at hw; simp at hw; exact hw.1
      exact (modInv_spec p w hp hw0 hwp).2.1)
    hinv_fourth
    (fun w hwp hw => by
      have hw0 : 0 < w := by unfold isPosFourthBool at hw; simp at hw; exact hw.1
      exact modInv_involutive p w hp hw0 hwp)
    (fun w hwp hw hfix => by
      have hw0 : 0 < w := by unfold isPosFourthBool at hw; simp at hw; exact hw.1
      exact modInv_fixed_iff p w hp hw0 hwp hfix)
  unfold isPosFourthBool at hlast4
  simp only [Bool.and_eq_true, decide_eq_true_eq, anyLt_iff, beq_iff_eq] at hlast4
  rcases hlast4 with ⟨_, zeta, hzlt, hz0, hz4⟩
  refine ⟨zeta, hz0, hzlt, ?_⟩
  have hd := Nat.div_add_mod (zeta * zeta * zeta * zeta) p
  rw [hz4] at hd
  have hsum : zeta * zeta * zeta * zeta + 1 = p * ((zeta * zeta * zeta * zeta) / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hsum, Nat.mul_mod_right]

theorem prime_mod8_one_two_is_qr (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1) :
    IsQR p 2 := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  rcases prime_mod8_one_fourth_root_neg_one p hp hp8 with ⟨z, _, _, hz4_mod⟩
  let m := p - 2
  have hm_eq : m + 1 + 1 = p := by omega
  let z2 := z * z
  let z4 := z2 * z2
  let u3 := (m + 1) * (z * z2)
  let w := z + u3
  have hz4_eq : z * z * z * z = z4 := by dsimp only [z2, z4]; ac_rfl
  rw [hz4_eq] at hz4_mod
  have hid : w * w + ((z4 + 1) + (z4 + 1)) =
      (1 + 1) + z2 * (z4 + 1) + (m + 1 + 1) * ((z4 + z4) + m * (z2 * z4)) := by
    have hexp : w * w = z * z + z * u3 + (u3 * z + u3 * u3) := by
      dsimp only [w]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ha : z * u3 = (m + 1) * z4 := by
      dsimp only [u3]
      have hc2 : z * (z * z2) = z4 := by dsimp only [z2, z4]; ac_rfl
      have h1 : z * ((m + 1) * (z * z2)) = (m + 1) * (z * (z * z2)) := by ac_rfl
      rw [h1, hc2]
    have hb : u3 * z = (m + 1) * z4 := by rw [Nat.mul_comm, ha]
    have hc : u3 * u3 = (m + 1) * (m + 1) * (z2 * z4) := by
      dsimp only [u3]
      have hc1 : (z * z2) * (z * z2) = z2 * z4 := by dsimp only [z2, z4]; ac_rfl
      have h1 : ((m + 1) * (z * z2)) * ((m + 1) * (z * z2)) = (m + 1) * (m + 1) * ((z * z2) * (z * z2)) := by ac_rfl
      rw [h1, hc1]
    have hd : z * z = z2 := rfl
    rw [hexp, ha, hb, hc, hd]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; ac_rfl
  rcases Nat.dvd_of_mod_eq_zero hz4_mod with ⟨k, hk⟩
  rw [hm_eq, hk] at hid
  have h11 : 1 + 1 = 2 := rfl
  rw [h11] at hid
  have hmod : (w * w) % p = 2 % p := by
    have hl : (w * w + (p * k + p * k)) % p = (w * w) % p := by
      have : p * k + p * k = (k + k) * p := by simp only [Nat.add_mul]; ac_rfl
      rw [this, Nat.add_mul_mod_self_right]
    have hr : (2 + z2 * (p * k) + p * ((z4 + z4) + m * (z2 * z4))) % p = 2 % p := by
      have hmul : 2 + z2 * (p * k) + p * ((z4 + z4) + m * (z2 * z4)) =
          2 + (z2 * k + ((z4 + z4) + m * (z2 * z4))) * p := by
        simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      rw [hmul, Nat.add_mul_mod_self_right]
    rw [← hl, hid, hr]
  exact ⟨w % p, Nat.mod_lt _ (by omega), by rw [← Nat.mul_mod, hmod]⟩

theorem isQR_mul (p a b : Nat) (hp : IsPrime p) (ha : IsQR p a) (hb : IsQR p b) :
    IsQR p (a * b) := by
  rcases ha with ⟨ra, _, hrasq⟩; rcases hb with ⟨rb, _, hrbsq⟩
  refine ⟨(ra * rb) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hm : (ra * rb) * (ra * rb) = (ra * ra) * (rb * rb) := by ac_rfl
  rw [hm, Nat.mul_mod, hrasq, hrbsq, ← Nat.mul_mod]

def findLeastQNR (p y0 k fuel : Nat) : Nat :=
  match fuel with
  | 0 => y0
  | fuel' + 1 => if isPosQRBool p k == false then k else findLeastQNR p y0 (k + 1) fuel'

theorem findLeastQNR_spec (p y0 k fuel : Nat) (hy0 : isPosQRBool p y0 = false)
    (hk : 1 ≤ k) (hky : k ≤ y0) (hfuel : y0 - k ≤ fuel)
    (hprev : ∀ m : Nat, 1 ≤ m → m < k → isPosQRBool p m = true) :
    1 ≤ findLeastQNR p y0 k fuel ∧ findLeastQNR p y0 k fuel ≤ y0 ∧
      isPosQRBool p (findLeastQNR p y0 k fuel) = false ∧
      (∀ m : Nat, 1 ≤ m → m < findLeastQNR p y0 k fuel → isPosQRBool p m = true) := by
  induction fuel generalizing k with
  | zero =>
    have hkeq : k = y0 := by omega
    subst hkeq; simp only [findLeastQNR]; exact ⟨hk, Nat.le_refl k, hy0, hprev⟩
  | succ fuel' ih =>
    simp only [findLeastQNR]; split
    · next hb => rw [beq_iff_eq] at hb; exact ⟨hk, hky, hb, hprev⟩
    · next hnb =>
      have hkt : isPosQRBool p k = true := by cases h : isPosQRBool p k <;> simp_all
      have hklt : k < y0 := by
        by_cases heq : k = y0
        · subst heq; rw [hy0] at hkt; contradiction
        · omega
      apply ih (k + 1) (by omega) (by omega) (by omega)
      intro m hm1 hmlt
      by_cases hmk : m = k
      · subst hmk; exact hkt
      · exact hprev m hm1 (by omega)

/-- Theorem 2: Unconditional existence of least odd prime non-residue `ell < p` for `p ≡ 1 (mod 8)`. -/
theorem prime_mod8_one_exists_odd_prime_qnr (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1) :
    ∃ ell : Nat, IsPrime ell ∧ 3 ≤ ell ∧ ell < p ∧ ¬ IsQR p ell ∧
      (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  have hcnt_qr := count_pos_qr_eq_half p hp (by omega)
  have hcnt_pos := countLt_pos_of_gt_one p
  rcases exists_diff_of_countLt_lt p (isPosQRBool p) (fun y => decide (0 < y)) (by omega)
    with ⟨y0, hy0p, hy0_pos_b, hy0_nqr⟩
  have hy0_ge1 : 1 ≤ y0 := by simp at hy0_pos_b; omega
  rcases findLeastQNR_spec p y0 1 y0 hy0_nqr (by decide) hy0_ge1 (by omega) (fun _ _ _ => by omega)
    with ⟨hell1, helly0, hell_false, hell_min⟩
  let ell := findLeastQNR p y0 1 y0
  have hell_lt_p : ell < p := by omega
  have hell_nqr : ¬ IsQR p ell := by
    intro hqr
    have ht := (isPosQRBool_iff_IsQR p ell hp hell1 hell_lt_p).mpr hqr
    rw [hell_false] at ht; contradiction
  have h1_qr : IsQR p 1 := ⟨1, by omega, by simp⟩
  have h2_qr : IsQR p 2 := prime_mod8_one_two_is_qr p hp hp8
  have hell_ge3 : 3 ≤ ell := by
    by_cases h1 : ell = 1
    · rw [h1] at hell_nqr; exact absurd h1_qr hell_nqr
    · by_cases h2 : ell = 2
      · rw [h2] at hell_nqr; exact absurd h2_qr hell_nqr
      · omega
  have hell_prime : IsPrime ell := by
    refine ⟨by omega, ?_⟩
    intro d ⟨q, hq⟩
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hde : d = ell
      · exact Or.inr hde
      · exfalso
        have hd_pos : 0 < d := by cases d with | zero => simp at hq; omega | succ d' => exact Nat.zero_lt_succ d'
        have hq_pos : 0 < q := by cases q with | zero => simp at hq; omega | succ q' => exact Nat.zero_lt_succ q'
        have hd_lt : d < ell := by
          have hq_gt1 : 1 < q := by
            by_cases hq1 : q = 1
            · subst hq1; rw [Nat.mul_one] at hq; exact absurd hq.symm hde
            · omega
          have := Nat.mul_lt_mul_of_pos_left hq_gt1 hd_pos; omega
        have hq_lt : q < ell := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < d) hq_pos; omega
        have hd_qr := (isPosQRBool_iff_IsQR p d hp hd_pos (by omega)).mp (hell_min d hd_pos hd_lt)
        have hq_qr := (isPosQRBool_iff_IsQR p q hp hq_pos (by omega)).mp (hell_min q hq_pos hq_lt)
        have hprod_qr := isQR_mul p d q hp hd_qr hq_qr
        rw [← hq] at hprod_qr; exact hell_nqr hprod_qr
  refine ⟨ell, hell_prime, hell_ge3, hell_lt_p, hell_nqr, ?_⟩
  intro m hm1 hmlt
  exact (isPosQRBool_iff_IsQR p m hp hm1 (by omega)).mp (hell_min m hm1 hmlt)

/-! ### Section 2: Dual `(J, d)` Reparametrization & Sharp Universal Type II Shift Bounds (`11c <= p+36`, `19c <= p+100`) -/

/-- Theorem 4: Unconditional soundness of Dual `(J, d)` Type II equation `(4 * J - 1) * c = p + 4 * d` with `d | J^2`
    (ZERO side inequalities `d < J * c` or `c < 3 * p` or `¬ (p | c)` required!). -/
theorem es_of_dual_J_d (p J d c : Nat) (hp : 0 < p) (hJ : 0 < J) (hd : 0 < d) (_hc : 0 < c)
    (hdvd : d ∣ J * J) (heq : (4 * J - 1) * c = p + 4 * d) : ES p := by
  rcases hdvd with ⟨w, hw⟩
  have hw_pos : 0 < w := by
    cases w with
    | zero => rw [Nat.mul_zero] at hw; have := Nat.mul_pos hJ hJ; omega
    | succ w' => exact Nat.zero_lt_succ w'
  -- Automatic positivity `d < J * c`: `(4 * J - 1) * (J * c) = J * p + 4 * J * d > (4 * J - 1) * d`
  have hd_lt_Jc : d < J * c := by
    have hmul : (4 * J - 1) * (J * c) = J * p + 4 * J * d := by
      have h1 : (4 * J - 1) * (J * c) = J * ((4 * J - 1) * c) := by ac_rfl
      rw [h1, heq, Nat.mul_add]
      have h2 : J * (4 * d) = 4 * J * d := by ac_rfl
      rw [h2]
    have hlt_rhs : (4 * J - 1) * d < J * p + 4 * J * d := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : 0 < J * p := Nat.mul_pos hJ hp
      omega
    by_cases hge : J * c ≤ d
    · have := Nat.mul_le_mul_left (4 * J - 1) hge; omega
    · omega
  -- Automatic positivity `J < w * c`: `d * (4 * J - 1) * (w * c) = J^2 * (p + 4 * d) > d * (4 * J - 1) * J`
  have hJ_lt_wc : J < w * c := by
    have hmul : d * ((4 * J - 1) * (w * c)) = J * J * p + 4 * J * J * d := by
      have h1 : d * ((4 * J - 1) * (w * c)) = (d * w) * ((4 * J - 1) * c) := by ac_rfl
      rw [h1, ← hw, heq, Nat.mul_add]
      have h2 : J * J * (4 * d) = 4 * J * J * d := by ac_rfl
      rw [h2]
    have hlt_rhs : d * ((4 * J - 1) * J) < J * J * p + 4 * J * J * d := by
      have hsub : d * ((4 * J - 1) * J) = 4 * J * J * d - J * d := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_left_distrib]
        have ha : d * (4 * J * J) = 4 * J * J * d := by ac_rfl
        have hb : d * J = J * d := Nat.mul_comm d J
        rw [ha, hb]
      have hJp : 0 < J * J * p := Nat.mul_pos (Nat.mul_pos hJ hJ) hp
      omega
    by_cases hge : w * c ≤ J
    · have := Nat.mul_le_mul_left d (Nat.mul_le_mul_left (4 * J - 1) hge); omega
    · omega
  let X := J * c - d
  let V := w * c - J
  have hX_pos : 0 < X := by dsimp only [X]; omega
  have hV_pos : 0 < V := by dsimp only [V]; omega
  have hwX : w * X = J * V := by
    dsimp only [X, V]
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have h1 : w * (J * c) = J * (w * c) := by ac_rfl
    have h2 : w * d = J * J := by rw [Nat.mul_comm, ← hw]
    rw [h1, h2]
  have hJV_ge : J + V ≤ 4 * (J * V) := by
    have hJ1 : J ≤ J * V := by have := Nat.mul_le_mul_left J hV_pos; rw [Nat.mul_one] at this; exact this
    have hV1 : V ≤ J * V := by have := Nat.mul_le_mul_right V hJ; rw [Nat.one_mul] at this; exact this
    omega
  have hwp : w * p = 4 * J * V - J - V := by
    have hp_eq : p = (4 * J - 1) * c - 4 * d := by omega
    have hwc : w * c = J + V := by dsimp only [V]; omega
    rw [hp_eq, Nat.mul_sub_left_distrib]
    have h1 : w * ((4 * J - 1) * c) = (4 * J - 1) * (w * c) := by ac_rfl
    have h2 : w * (4 * d) = 4 * J * J := by
      calc w * (4 * d) = 4 * (d * w) := by ac_rfl
        _ = 4 * (J * J) := by rw [← hw]
        _ = 4 * J * J := by ac_rfl
    rw [h1, hwc, h2, Nat.sub_mul, Nat.one_mul, Nat.mul_add]
    have h4JV_assoc : 4 * J * V = 4 * (J * V) := by ac_rfl
    omega
  refine ⟨X, p * J, p * V, hX_pos, Nat.mul_pos hp hJ, Nat.mul_pos hp hV_pos, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hw_pos
  have hl : w * (4 * X * (p * J) * (p * V)) = 4 * (w * X) * J * V * (p * p) := by ac_rfl
  have hr : w * (p * (X * (p * J) + X * (p * V) + (p * J) * (p * V))) =
      ((w * X) * (J + V) + (w * p) * J * V) * (p * p) := by
    simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  rw [hl, hr, hwX, hwp]
  have hmid : (J * V) * (J + V) + (4 * J * V - J - V) * J * V = 4 * (J * V) * J * V := by
    have h4JV_assoc : 4 * J * V = 4 * (J * V) := by ac_rfl
    have hge : J + V ≤ 4 * J * V := by rw [h4JV_assoc]; exact hJV_ge
    have hsub : (4 * J * V - J - V) = 4 * J * V - (J + V) := by omega
    rw [hsub, Nat.sub_mul, Nat.sub_mul]
    have ha : (J + V) * J * V = (J * V) * (J + V) := by ac_rfl
    have hb : 4 * J * V * J * V = 4 * (J * V) * J * V := by ac_rfl
    rw [ha, hb]
    have hle_prod : (J * V) * (J + V) ≤ 4 * (J * V) * J * V := by
      have h4 : 4 * (J * V) * J * V = (J * V) * (4 * J * V) := by ac_rfl
      rw [h4]; exact Nat.mul_le_mul_left (J * V) hge
    omega
  rw [hmid]

/-- Theorem 5a: Shifted-prime quadratic divisor corollary — if `p + 4 * m^2` has ANY divisor `r ≡ -1 (mod 4 * m)`, then `ES p`. -/
theorem es_of_p_plus_4m2_div (p m r : Nat) (hp : 0 < p) (hm : 0 < m)
    (hmod : (r + 1) % (4 * m) = 0) (hdvd : r ∣ p + 4 * m * m) : ES p := by
  rcases Nat.dvd_of_mod_eq_zero hmod with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k' => exact Nat.zero_lt_succ k'
  rcases hdvd with ⟨c, hc_eq⟩
  have hc_pos : 0 < c := by
    cases c with
    | zero => rw [Nat.mul_zero] at hc_eq; omega
    | succ c' => exact Nat.zero_lt_succ c'
  let J := m * k
  have hJ_pos : 0 < J := Nat.mul_pos hm hk_pos
  have hr_eq : r = 4 * J - 1 := by
    dsimp only [J]
    have : 4 * (m * k) = (4 * m) * k := by ac_rfl
    omega
  have hd_dvd : (m * m) ∣ J * J := ⟨k * k, by dsimp only [J]; ac_rfl⟩
  rw [hr_eq] at hc_eq
  have h4m2 : p + 4 * m * m = p + 4 * (m * m) := by ac_rfl
  rw [h4m2] at hc_eq
  exact es_of_dual_J_d p J (m * m) c hp hJ_pos (Nat.mul_pos hm hm) hc_pos hd_dvd hc_eq.symm

/-- Theorem 5b: `d = 1` special case — if `p + 4` has ANY divisor `r ≡ 3 (mod 4)` (i.e. `p + 4` is not composed solely of primes `≡ 1 (mod 4)`), then `ES p`. -/
theorem es_of_p_plus_4_div_mod4_three (p r : Nat) (hp : 0 < p) (hr3 : r % 4 = 3) (hdvd : r ∣ p + 4) : ES p := by
  have h4 : p + 4 = p + 4 * 1 * 1 := by omega
  rw [h4] at hdvd
  exact es_of_p_plus_4m2_div p 1 r hp (by decide) (by omega) hdvd

/-- Two-branch square-divisor soundness (`>>2` Section B). -/
theorem two_branch_sq_sound (p c d : Nat) (hp : IsPrime p)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0)
    (hd_pos : 0 < d) (hd_dvd : d ∣ ((p + c) / 4) * ((p + c) / 4))
    (hbranch : (d + (p + c) / 4) % c = 0 ∨ (d + p * ((p + c) / 4)) % c = 0) :
    ES p := by
  let x := (p + c) / 4
  have hp0 : 0 < p := by have := hp.1; omega
  have hc0 : 0 < c := by omega
  have hx_eq : 4 * x = p + c := by dsimp only [x]; omega
  have hx0 : 0 < x := by omega
  have hcp : c.Coprime p := by
    rcases hp.2 (Nat.gcd c p) (Nat.gcd_dvd_right c p) with h1 | hpeq
    · exact h1
    · exfalso; have : p ∣ c := by rw [← hpeq]; exact Nat.gcd_dvd_left c p
      exact hp_ndvd_c this
  have hcx : c.Coprime x := by
    let g := Nat.gcd c x
    have hgc : g ∣ c := Nat.gcd_dvd_left c x
    have hgx : g ∣ x := Nat.gcd_dvd_right c x
    have hgp : g ∣ p := by
      rcases hgc with ⟨qc, hqc⟩; rcases hgx with ⟨qx, hqx⟩
      refine ⟨4 * qx - qc, ?_⟩
      have hle : qc ≤ 4 * qx := by
        by_cases hgt : 4 * qx < qc
        · have := Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_left x hc0)
          dsimp only [g] at hqc hqx
          have h4m : c.gcd x * (4 * qx) = 4 * (c.gcd x * qx) := by ac_rfl
          omega
        · omega
      rw [Nat.mul_sub_left_distrib]
      have h4gx : g * (4 * qx) = 4 * (g * qx) := by ac_rfl
      rw [h4gx, ← hqx, ← hqc]; omega
    rcases hp.2 g hgp with h1 | hpeq
    · exact h1
    · exfalso; rw [hpeq] at hgc; exact hp_ndvd_c hgc
  rcases hbranch with hII | hI
  · rcases Nat.dvd_of_mod_eq_zero hII with ⟨J, hJ_eq⟩
    have hJ0 : 0 < J := by
      cases J with
      | zero => rw [Nat.mul_zero] at hJ_eq; omega
      | succ J' => exact Nat.zero_lt_succ J'
    have h4eq : (4 * J - 1) * c = p + 4 * d := by
      rw [Nat.sub_mul, Nat.one_mul]
      have h4Jc : 4 * J * c = 4 * (c * J) := by ac_rfl
      rw [h4Jc, ← hJ_eq]; omega
    have hdc : d.Coprime c := by
      let g := Nat.gcd d c
      have hgd : g ∣ d := Nat.gcd_dvd_left d c
      have hgc : g ∣ c := Nat.gcd_dvd_right d c
      have hgx2 : g ∣ x * x := Nat.dvd_trans hgd hd_dvd
      -- Every prime factor of `g > 1` would divide `c` and `x * x`, hence `x`, contradicting `c.Coprime x`!
      by_cases hg1 : g = 1
      · exact hg1
      · exfalso
        have hg2 : 2 ≤ g := by
          have := Nat.gcd_pos_of_pos_left c hd_pos; omega
        rcases exists_prime_factor_of_ge_two g hg2 with ⟨r, hrp, hrg⟩
        have hrc : r ∣ c := Nat.dvd_trans hrg hgc
        have hrx : r ∣ x := by
          rcases prime_dvd_mul hrp (Nat.dvd_trans hrg hgx2) with h1 | h2
          · exact h1
          · exact h2
        have hr1 : r ∣ Nat.gcd c x := Nat.dvd_gcd hrc hrx
        rw [hcx] at hr1
        have := Nat.le_of_dvd (by decide) hr1; have := hrp.1; omega
    have hd_J2 : d ∣ J * J := by
      have hd_Jc2 : d ∣ (c * J) * (c * J) := by
        rcases hd_dvd with ⟨e, he⟩
        refine ⟨d + (x + x) + e, ?_⟩
        rw [← hJ_eq]
        calc (d + x) * (d + x) = d * d + d * (x + x) + x * x := by
              simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
          _ = d * d + d * (x + x) + d * e := by dsimp only [x] at he ⊢; rw [he]
          _ = d * (d + (x + x) + e) := by simp only [Nat.mul_add, Nat.add_assoc]
      have hccJ : (c * J) * (c * J) = (c * c) * (J * J) := by ac_rfl
      rw [hccJ] at hd_Jc2
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hdc hdc) hd_Jc2
    exact es_of_dual_J_d p J d c hp0 hJ0 hd_pos hc0 hd_J2 h4eq
  · -- Type I branch (`c | d + p * x`):
    rcases hd_dvd with ⟨e, hde⟩
    have he0 : 0 < e := by
      cases e with
      | zero => rw [Nat.mul_zero] at hde; dsimp only [x] at hx0; have := Nat.mul_pos hx0 hx0; omega
      | succ e' => exact Nat.zero_lt_succ e'
    rcases Nat.dvd_of_mod_eq_zero hI with ⟨u, hu_eq⟩
    have hu0 : 0 < u := by
      cases u with
      | zero => rw [Nat.mul_zero] at hu_eq; omega
      | succ u' => exact Nat.zero_lt_succ u'
    have hc_px : c.Coprime (p * x) := Nat.Coprime.mul_right hcp hcx
    have hc_dvd_xpe : c ∣ x + p * e := by
      have hdvd_mul : c ∣ (p * x) * (x + p * e) := by
        refine ⟨p * e * u, ?_⟩
        calc (p * x) * (x + p * e) = p * (x * x) + p * p * x * e := by simp only [Nat.mul_add]; ac_rfl
          _ = p * (d * e) + p * p * x * e := by rw [hde]
          _ = p * e * (d + p * x) := by simp only [Nat.mul_add]; ac_rfl
          _ = p * e * (c * u) := by rw [hu_eq]
          _ = c * (p * e * u) := by ac_rfl
      exact Nat.Coprime.dvd_of_dvd_mul_left hc_px hdvd_mul
    rcases hc_dvd_xpe with ⟨v, hv_eq⟩
    have hv0 : 0 < v := by
      cases v with
      | zero => rw [Nat.mul_zero] at hv_eq; omega
      | succ v' => exact Nat.zero_lt_succ v'
    refine ⟨x, u, p * v, hx0, hu0, Nat.mul_pos hp0 hv0, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hc0 hc0)
    have hl : (c * c) * (4 * x * u * (p * v)) = 4 * p * x * ((c * u) * (c * v)) := by ac_rfl
    have hr : (c * c) * (p * (x * u + x * (p * v) + u * (p * v))) =
        p * (c * x * (c * u) + c * p * x * (c * v) + p * ((c * u) * (c * v))) := by
      simp only [Nat.mul_add]; ac_rfl
    rw [hl, hr, ← hu_eq, ← hv_eq]
    have hprod_I : (d + p * x) * (x + p * e) = x * (d + (p * x + p * x) + p * p * e) := by
      calc (d + p * x) * (x + p * e) = d * x + p * (d * e) + p * x * x + p * p * x * e := by
            simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
        _ = d * x + p * (x * x) + p * x * x + p * p * x * e := by rw [← hde]
        _ = x * (d + (p * x + p * x) + p * p * e) := by simp only [Nat.mul_add]; ac_rfl
    have hlin_I : c * x * (d + p * x) + c * p * x * (x + p * e) =
        c * x * (d + (p * x + p * x) + p * p * e) := by simp only [Nat.mul_add]; ac_rfl
    rw [hprod_I, hlin_I]
    let T := d + (p * x + p * x) + p * p * e
    calc 4 * p * x * (x * T) = (4 * x) * (p * x * T) := by ac_rfl
      _ = (p + c) * (p * x * T) := by rw [hx_eq]
      _ = p * (c * x * T + p * (x * T)) := by simp only [Nat.add_mul, Nat.mul_add]; ac_rfl

/-- Theorem 6: Exact Shift-Eliminated Bijection for Odd-Shift Type II —
    For any prime `p` and odd shift `c` with `¬ (p ∣ c)` and `(p + c) % 4 = 0`, put `x = (p + c) / 4`.
    A divisor `d ∣ x^2` satisfies `(d + x) % c = 0` iff `∃ J > 0, d ∣ J^2 ∧ (4 * J - 1) * c = p + 4 * d`. -/
theorem type2_odd_shift_iff_dual_J_d (p c d : Nat) (hp : IsPrime p)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0) (hd_pos : 0 < d) :
    (d ∣ ((p + c) / 4) * ((p + c) / 4) ∧ (d + (p + c) / 4) % c = 0) ↔
      (∃ J : Nat, 0 < J ∧ d ∣ J * J ∧ (4 * J - 1) * c = p + 4 * d) := by
  let x := (p + c) / 4
  have hp0 : 0 < p := by have := hp.1; omega
  have hc0 : 0 < c := by omega
  have hx_eq : 4 * x = p + c := by dsimp only [x]; omega
  constructor
  · rintro ⟨hd_dvd, hmod⟩
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨J, hJ_eq⟩
    have hJ0 : 0 < J := by
      cases J with
      | zero => rw [Nat.mul_zero] at hJ_eq; omega
      | succ J' => exact Nat.zero_lt_succ J'
    have hcx : c.Coprime x := by
      let g := Nat.gcd c x
      have hgc : g ∣ c := Nat.gcd_dvd_left c x
      have hgx : g ∣ x := Nat.gcd_dvd_right c x
      have hgp : g ∣ p := by
        rcases hgc with ⟨qc, hqc⟩; rcases hgx with ⟨qx, hqx⟩
        refine ⟨4 * qx - qc, ?_⟩
        have hle : qc ≤ 4 * qx := by
          by_cases hgt : 4 * qx < qc
          · have := Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_left x hc0)
            dsimp only [g] at hqc hqx
            have h4m : c.gcd x * (4 * qx) = 4 * (c.gcd x * qx) := by ac_rfl
            omega
          · omega
        rw [Nat.mul_sub_left_distrib]
        have h4gx : g * (4 * qx) = 4 * (g * qx) := by ac_rfl
        rw [h4gx, ← hqx, ← hqc]; omega
      rcases hp.2 g hgp with h1 | hpeq
      · exact h1
      · exfalso; rw [hpeq] at hgc; exact hp_ndvd_c hgc
    have hdc : d.Coprime c := by
      let g := Nat.gcd d c
      have hgd : g ∣ d := Nat.gcd_dvd_left d c
      have hgc : g ∣ c := Nat.gcd_dvd_right d c
      have hgx2 : g ∣ x * x := Nat.dvd_trans hgd hd_dvd
      by_cases hg1 : g = 1
      · exact hg1
      · exfalso
        have hg2 : 2 ≤ g := by have := Nat.gcd_pos_of_pos_left c hd_pos; omega
        rcases exists_prime_factor_of_ge_two g hg2 with ⟨r, hrp, hrg⟩
        have hrc : r ∣ c := Nat.dvd_trans hrg hgc
        have hrx : r ∣ x := by
          rcases prime_dvd_mul hrp (Nat.dvd_trans hrg hgx2) with h1 | h2
          · exact h1
          · exact h2
        have hr1 : r ∣ Nat.gcd c x := Nat.dvd_gcd hrc hrx
        rw [hcx] at hr1
        have := Nat.le_of_dvd (by decide) hr1; have := hrp.1; omega
    have hd_J2 : d ∣ J * J := by
      rcases hd_dvd with ⟨e, he⟩
      have hd_Jc2 : d ∣ (c * c) * (J * J) := by
        refine ⟨d + (x + x) + e, ?_⟩
        have hccJ : (c * c) * (J * J) = (c * J) * (c * J) := by ac_rfl
        rw [hccJ, ← hJ_eq]
        calc (d + x) * (d + x) = d * d + d * (x + x) + x * x := by
              simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
          _ = d * d + d * (x + x) + d * e := by dsimp only [x] at he ⊢; rw [he]
          _ = d * (d + (x + x) + e) := by simp only [Nat.mul_add, Nat.add_assoc]
      exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hdc hdc) hd_Jc2
    refine ⟨J, hJ0, hd_J2, ?_⟩
    rw [Nat.sub_mul, Nat.one_mul]
    have h4Jc : 4 * J * c = 4 * (c * J) := by ac_rfl
    rw [h4Jc, ← hJ_eq]; omega
  · rintro ⟨J, hJ0, ⟨w, hw⟩, heq⟩
    have h4dx : 4 * (d + x) = 4 * (J * c) := by
      have hsub : (4 * J - 1) * c = 4 * (J * c) - c := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : 4 * J * c = 4 * (J * c) := by ac_rfl
        rw [this]
      dsimp only [x] at hx_eq ⊢
      omega
    have hdx_eq : d + x = J * c := by omega
    refine ⟨?_, ?_⟩
    · have hx_sub : x = J * c - d := by omega
      have hdw : d * (w * (c * c)) = (J * c) * (J * c) := by
        calc d * (w * (c * c)) = (d * w) * (c * c) := by ac_rfl
          _ = (J * J) * (c * c) := by rw [← hw]
          _ = (J * c) * (J * c) := by ac_rfl
      have hsq : x * x + d * (J * c + J * c) = (J * c) * (J * c) + d * d := by
        have hJc_u : J * c = x + d := by omega
        rw [hJc_u]
        simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      have hge : J * c + J * c ≤ w * (c * c) + d := by
        by_cases hlt : w * (c * c) + d < J * c + J * c
        · have hmul := Nat.mul_lt_mul_of_pos_left hlt hd_pos
          rw [Nat.mul_add, hdw] at hmul; omega
        · omega
      refine ⟨w * (c * c) + d - (J * c + J * c), ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_add, hdw]
      change x * x = (J * c) * (J * c) + d * d - d * (J * c + J * c)
      omega
    · dsimp only [x] at hdx_eq ⊢
      rw [hdx_eq, Nat.mul_comm J c, Nat.mul_mod_right]

/-- Theorem 7: Conjugate Symmetry of the Dual `(J, d)` System —
    If `J^2 = d * w` and `(4 * J - 1) * c = p + 4 * d`, then `V = w * c - J > 0` and
    `e = w * c^2 + d - 2 * J * c > 0` satisfy `V^2 = e * w` (`e ∣ V^2`), `(4 * V - 1) * c = p + 4 * e`,
    `w * p = 4 * J * V - J - V`, and `w * c = J + V`. -/
theorem dual_J_d_conjugate_symmetry (p J d w c : Nat)
    (hp : 0 < p) (hJ : 0 < J) (hd : 0 < d) (hw_eq : J * J = d * w)
    (heq : (4 * J - 1) * c = p + 4 * d) :
    let V := w * c - J
    let e := w * (c * c) + d - 2 * J * c
    0 < w ∧ 0 < V ∧ 0 < e ∧ V * V = e * w ∧ (4 * V - 1) * c = p + 4 * e ∧
      w * p = 4 * J * V - J - V ∧ w * c = J + V := by
  have hw_pos : 0 < w := by
    cases w with
    | zero => rw [Nat.mul_zero] at hw_eq; have := Nat.mul_pos hJ hJ; omega
    | succ w' => exact Nat.zero_lt_succ w'
  have hd_lt_Jc : d < J * c := by
    have hmul : (4 * J - 1) * (J * c) = J * p + 4 * J * d := by
      have h1 : (4 * J - 1) * (J * c) = J * ((4 * J - 1) * c) := by ac_rfl
      rw [h1, heq, Nat.mul_add]
      have h2 : J * (4 * d) = 4 * J * d := by ac_rfl
      rw [h2]
    have hlt_rhs : (4 * J - 1) * d < J * p + 4 * J * d := by
      rw [Nat.sub_mul, Nat.one_mul]; have := Nat.mul_pos hJ hp; omega
    by_cases hge : J * c ≤ d
    · have := Nat.mul_le_mul_left (4 * J - 1) hge; omega
    · omega
  have hJ_lt_wc : J < w * c := by
    have hmul : d * ((4 * J - 1) * (w * c)) = J * J * p + 4 * J * J * d := by
      have h1 : d * ((4 * J - 1) * (w * c)) = (d * w) * ((4 * J - 1) * c) := by ac_rfl
      rw [h1, ← hw_eq, heq, Nat.mul_add]
      have h2 : J * J * (4 * d) = 4 * J * J * d := by ac_rfl
      rw [h2]
    have hlt_rhs : d * ((4 * J - 1) * J) < J * J * p + 4 * J * J * d := by
      have hsub : d * ((4 * J - 1) * J) = 4 * J * J * d - J * d := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_left_distrib]
        have ha : d * (4 * J * J) = 4 * J * J * d := by ac_rfl
        have hb : d * J = J * d := Nat.mul_comm d J
        rw [ha, hb]
      have := Nat.mul_pos (Nat.mul_pos hJ hJ) hp; omega
    by_cases hge : w * c ≤ J
    · have := Nat.mul_le_mul_left d (Nat.mul_le_mul_left (4 * J - 1) hge); omega
    · omega
  dsimp only
  let V := w * c - J
  let x := J * c - d
  have hx_pos : 0 < x := by dsimp only [x]; omega
  have h2Jc_eq : 2 * J * c = J * c + J * c := by
    have : 2 * J * c = 2 * (J * c) := by ac_rfl
    omega
  have hde_x2 : d * (w * (c * c) + d) = x * x + d * (2 * J * c) := by
    have hdw : d * (w * (c * c)) = (J * c) * (J * c) := by
      calc d * (w * (c * c)) = (d * w) * (c * c) := by ac_rfl
        _ = (J * J) * (c * c) := by rw [← hw_eq]
        _ = (J * c) * (J * c) := by ac_rfl
    rw [Nat.mul_add, hdw, h2Jc_eq]
    have hJc : J * c = x + d := by dsimp only [x]; omega
    rw [hJc]
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  have he_ge : 2 * J * c < w * (c * c) + d := by
    by_cases hle : w * (c * c) + d ≤ 2 * J * c
    · have := Nat.mul_le_mul_left d hle
      have := Nat.mul_pos hx_pos hx_pos; omega
    · omega
  let e := w * (c * c) + d - 2 * J * c
  have hde : d * e = x * x := by
    dsimp only [e]; rw [Nat.mul_sub_left_distrib]; omega
  have hV_pos : 0 < V := by dsimp only [V]; omega
  have he_pos : 0 < e := by dsimp only [e]; omega
  have hV2 : V * V = e * w := by
    apply Nat.eq_of_mul_eq_mul_left hd
    have hr : d * (e * w) = (d * e) * w := by ac_rfl
    rw [hr, hde]
    have hwX : w * x = J * V := by
      dsimp only [x, V]
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      have h1 : w * (J * c) = J * (w * c) := by ac_rfl
      have h2 : w * d = J * J := by rw [Nat.mul_comm, ← hw_eq]
      rw [h1, h2]
    apply Nat.eq_of_mul_eq_mul_left hw_pos
    have hl1 : w * (d * (V * V)) = (d * w) * (V * V) := by ac_rfl
    rw [hl1, ← hw_eq]
    have hl2 : (J * J) * (V * V) = (J * V) * (J * V) := by ac_rfl
    rw [hl2, ← hwX]
    ac_rfl
  have h4V : (4 * V - 1) * c = p + 4 * e := by
    change (4 * V - 1) * c = p + 4 * e
    have hp_eq : p + c + 4 * d = 4 * (J * c) := by
      rw [Nat.sub_mul, Nat.one_mul] at heq
      have : 4 * J * c = 4 * (J * c) := by ac_rfl
      omega
    have hV_mul : (4 * V - 1) * c = 4 * (w * (c * c)) - 4 * (J * c) - c := by
      dsimp only [V]
      rw [Nat.sub_mul, Nat.one_mul]
      have ha : 4 * (w * c - J) * c = (w * c - J) * (4 * c) := by ac_rfl
      rw [ha, Nat.sub_mul]
      have hb : w * c * (4 * c) = 4 * (w * (c * c)) := by ac_rfl
      have hc1 : J * (4 * c) = 4 * (J * c) := by ac_rfl
      rw [hb, hc1]
    have he_mul : 4 * e = 4 * (w * (c * c)) + 4 * d - 8 * (J * c) := by
      dsimp only [e]
      rw [Nat.mul_sub_left_distrib, Nat.mul_add, h2Jc_eq]
      have : 4 * (J * c + J * c) = 8 * (J * c) := by omega
      rw [this]
    have hwc_ge : J * c < w * (c * c) := by
      have hc0 : 0 < c := by
        cases c with | zero => simp at heq; omega | succ c' => exact Nat.zero_lt_succ c'
      have hmul := Nat.mul_lt_mul_of_pos_right hJ_lt_wc hc0
      have hwcc : w * c * c = w * (c * c) := by ac_rfl
      rw [hwcc] at hmul; exact hmul
    have he_ge' : 2 * (J * c) < w * (c * c) + d := by
      have : 2 * J * c = 2 * (J * c) := by ac_rfl
      omega
    rw [hV_mul, he_mul]
    omega
  have hwc : w * c = J + V := by dsimp only [V]; omega
  have hwp : w * p = 4 * J * V - J - V := by
    have hJV_ge : J + V ≤ 4 * (J * V) := by
      have hJ1 : J ≤ J * V := by have := Nat.mul_le_mul_left J hV_pos; rw [Nat.mul_one] at this; exact this
      have hV1 : V ≤ J * V := by have := Nat.mul_le_mul_right V hJ; rw [Nat.one_mul] at this; exact this
      omega
    have hp_eq : p = (4 * J - 1) * c - 4 * d := by omega
    rw [hp_eq, Nat.mul_sub_left_distrib]
    have h1 : w * ((4 * J - 1) * c) = (4 * J - 1) * (w * c) := by ac_rfl
    have h2 : w * (4 * d) = 4 * J * J := by
      calc w * (4 * d) = 4 * (d * w) := by ac_rfl
        _ = 4 * (J * J) := by rw [← hw_eq]
        _ = 4 * J * J := by ac_rfl
    rw [h1, hwc, h2, Nat.sub_mul, Nat.one_mul, Nat.mul_add]
    have h4JV_assoc : 4 * J * V = 4 * (J * V) := by ac_rfl
    omega
  exact ⟨hw_pos, hV_pos, he_pos, hV2, h4V, hwp, hwc⟩

/-- Helper extracting `p % 3 = 1`, `p % 5 ∈ {1, 4}`, `p % 7 ∈ {1, 2, 4}`, `p % 8 = 1` from `IsHardMod840 p`. -/
theorem hard_mod840_local_residues (p : Nat) (hh : IsHardMod840 p) :
    p % 8 = 1 ∧ p % 3 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) := by
  unfold IsHardMod840 at hh; dsimp only at hh
  have h8 : p % 8 = (p % 840) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 840)).symm
  have h3 : p % 3 = (p % 840) % 3 := (Nat.mod_mod_of_dvd p (by decide : 3 ∣ 840)).symm
  have h5 : p % 5 = (p % 840) % 5 := (Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840)).symm
  have h7 : p % 7 = (p % 840) % 7 := (Nat.mod_mod_of_dvd p (by decide : 7 ∣ 840)).symm
  rw [h8, h3, h5, h7]
  rcases hh with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Theorem 8: Residue Elimination of `J ∈ {1, 2, 4}` on ALL mod-840 hard numbers, and `J = 3` outside `p % 11 ∈ {7, 8, 10}`. -/
theorem hard_prime_no_dual_J_1_2_4 (p J d c : Nat) (hh : IsHardMod840 p)
    (hd : 0 < d) (hdvd : d ∣ J * J) (heq : (4 * J - 1) * c = p + 4 * d) :
    J ≠ 1 ∧ J ≠ 2 ∧ J ≠ 4 ∧ ((p % 11 ≠ 7 ∧ p % 11 ≠ 8 ∧ p % 11 ≠ 10) → J ≠ 3) := by
  rcases hard_mod840_local_residues p hh with ⟨_, hp3, hp5, hp7⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `J = 1`: `3 * c = p + 4 * d`, `d | 1 -> d = 1`, `p + 4 ≡ 2 (mod 3)`, impossible!
    intro hJ1; subst hJ1
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one hdvd
    subst hd1
    have hm : (3 * c) % 3 = (p + 4) % 3 := by simp at heq; rw [heq]
    omega
  · -- `J = 2`: `7 * c = p + 4 * d`, `d | 4 -> d ∈ {1, 2, 4}`, `p % 7 ∈ {1, 2, 4}` -> `(p + 4*d) % 7 != 0`!
    intro hJ2; subst hJ2
    have hdle : d ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 := by
      rcases hdvd with ⟨w, hw⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases h2 : d = 2
        · exact Or.inr (Or.inl h2)
        · by_cases h4 : d = 4
          · exact Or.inr (Or.inr h4)
          · have hd3 : d = 3 := by omega
            subst hd3; omega
    have hm : (7 * c) % 7 = (p + 4 * d) % 7 := by simp at heq; rw [heq]
    rcases hd_cases with rfl | rfl | rfl <;> rcases hp7 with h7 | h7 | h7 <;> omega
  · -- `J = 4`: `15 * c = p + 4 * d`, `d | 16 -> d ∈ {1, 2, 4, 8, 16}`!
    -- Mod 3 (`p % 3 = 1`) kills `{1, 4, 16}`; Mod 5 (`p % 5 ∈ {1, 4}`) kills `{2, 8}`!
    intro hJ4; subst hJ4
    have hdle : d ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 := by
      rcases hdvd with ⟨w, hw⟩
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
             d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hm3 : (15 * c) % 3 = (p + 4 * d) % 3 := by simp at heq; rw [heq]
    have hm5 : (15 * c) % 5 = (p + 4 * d) % 5 := by simp at heq; rw [heq]
    rcases hd_cases with rfl | rfl | rfl | rfl | rfl <;> rcases hp5 with h5 | h5 <;> omega
  · -- `J = 3`: `11 * c = p + 4 * d`, `d | 9 -> d ∈ {1, 3, 9}`, forcing `p % 11 ∈ {7, 10, 8}`!
    rintro ⟨hn7, hn8, hn10⟩ hJ3; subst hJ3
    have hdle : d ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hd_cases : d = 1 ∨ d = 3 ∨ d = 9 := by
      rcases hdvd with ⟨w, hw⟩
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hm11 : (11 * c) % 11 = (p + 4 * d) % 11 := by simp at heq; rw [heq]
    rcases hd_cases with rfl | rfl | rfl <;> omega

/-- Theorem 9a: Universal Hard-Prime Type II Shift Bound `11 * c <= p + 36`
    (explaining `>>9`/`>>10` with sharp equality at `p = 1801, c = 167`: `11 * 167 = 1801 + 36`). -/
theorem type2_hard_universal_bound_11c (p c d : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0)
    (hd_pos : 0 < d) (hd_dvd : d ∣ ((p + c) / 4) * ((p + c) / 4))
    (hII : (d + (p + c) / 4) % c = 0) :
    11 * c ≤ p + 36 := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases (type2_odd_shift_iff_dual_J_d p c d hp hc_odd hp_ndvd_c h4 hd_pos).mp ⟨hd_dvd, hII⟩
    with ⟨J, hJ0, ⟨w, hw_eq⟩, heq⟩
  have hsym := dual_J_d_conjugate_symmetry p J d w c hp0 hJ0 hd_pos hw_eq heq
  let V := w * c - J
  let e := w * (c * c) + d - 2 * J * c
  change 0 < w ∧ 0 < V ∧ 0 < e ∧ V * V = e * w ∧ (4 * V - 1) * c = p + 4 * e ∧
    w * p = 4 * J * V - J - V ∧ w * c = J + V at hsym
  rcases hsym with ⟨hw0, hV0, he0, hV2, h4V, hwp, hwc⟩
  rcases hard_prime_no_dual_J_1_2_4 p J d c hh hd_pos ⟨w, hw_eq⟩ heq with ⟨hJ1, hJ2, _, _⟩
  rcases hard_prime_no_dual_J_1_2_4 p V e c hh he0 ⟨w, hV2⟩ h4V with ⟨hV1, hV2_ne, _, _⟩
  have hJ3 : 3 ≤ J := by omega
  have hV3 : 3 ≤ V := by omega
  have hexp : 4 * ((J - 3) * (V - 3)) + 12 * J + 12 * V = 4 * (J * V) + 36 := by
    have hJa : (J - 3) + 3 = J := by omega
    have hVb : (V - 3) + 3 = V := by omega
    have hmul_ab : ((J - 3) + 3) * ((V - 3) + 3) = (J - 3) * (V - 3) + 3 * (J - 3) + 3 * (V - 3) + 9 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hJa, hVb] at hmul_ab
    omega
  have hw_ineq : w * (11 * c) ≤ w * (p + 36) := by
    have hl : w * (11 * c) = 11 * (w * c) := by ac_rfl
    have hr : w * (p + 36) = w * p + 36 * w := by rw [Nat.mul_add, Nat.mul_comm w 36]
    have h4assoc : 4 * J * V = 4 * (J * V) := by ac_rfl
    rw [hl, hwc, Nat.mul_add, hr, hwp, h4assoc]
    have hw36 : 36 ≤ 36 * w := by have := Nat.mul_le_mul_left 36 hw0; omega
    omega
  by_cases hgt : p + 36 < 11 * c
  · have := Nat.mul_lt_mul_of_pos_left hgt hw0; omega
  · omega

/-- Theorem 9b: Mod-11-Hard Type II Shift Bound `19 * c <= p + 100` (skipping `15 * c` identically across all 6 mod-840 classes,
    with sharp equality at `p = 3529, c = 191`: `19 * 191 = 3529 + 100`). -/
theorem type2_hard_mod11_bound_19c (p c d : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (h11 : p % 11 ≠ 7 ∧ p % 11 ≠ 8 ∧ p % 11 ≠ 10)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0)
    (hd_pos : 0 < d) (hd_dvd : d ∣ ((p + c) / 4) * ((p + c) / 4))
    (hII : (d + (p + c) / 4) % c = 0) :
    19 * c ≤ p + 100 := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases (type2_odd_shift_iff_dual_J_d p c d hp hc_odd hp_ndvd_c h4 hd_pos).mp ⟨hd_dvd, hII⟩
    with ⟨J, hJ0, ⟨w, hw_eq⟩, heq⟩
  have hsym := dual_J_d_conjugate_symmetry p J d w c hp0 hJ0 hd_pos hw_eq heq
  let V := w * c - J
  let e := w * (c * c) + d - 2 * J * c
  change 0 < w ∧ 0 < V ∧ 0 < e ∧ V * V = e * w ∧ (4 * V - 1) * c = p + 4 * e ∧
    w * p = 4 * J * V - J - V ∧ w * c = J + V at hsym
  rcases hsym with ⟨hw0, hV0, he0, hV2, h4V, hwp, hwc⟩
  rcases hard_prime_no_dual_J_1_2_4 p J d c hh hd_pos ⟨w, hw_eq⟩ heq with ⟨hJ1, hJ2, hJ4, hJ3_imp⟩
  rcases hard_prime_no_dual_J_1_2_4 p V e c hh he0 ⟨w, hV2⟩ h4V with ⟨hV1, hV2_ne, hV4, hV3_imp⟩
  have hJ3 := hJ3_imp h11
  have hV3 := hV3_imp h11
  have hJ5 : 5 ≤ J := by omega
  have hV5 : 5 ≤ V := by omega
  have hexp : 4 * ((J - 5) * (V - 5)) + 20 * J + 20 * V = 4 * (J * V) + 100 := by
    have hJa : (J - 5) + 5 = J := by omega
    have hVb : (V - 5) + 5 = V := by omega
    have hmul_ab : ((J - 5) + 5) * ((V - 5) + 5) = (J - 5) * (V - 5) + 5 * (J - 5) + 5 * (V - 5) + 25 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hJa, hVb] at hmul_ab
    omega
  have hw_ineq : w * (19 * c) ≤ w * (p + 100) := by
    have hl : w * (19 * c) = 19 * (w * c) := by ac_rfl
    have hr : w * (p + 100) = w * p + 100 * w := by rw [Nat.mul_add, Nat.mul_comm w 100]
    have h4assoc : 4 * J * V = 4 * (J * V) := by ac_rfl
    rw [hl, hwc, Nat.mul_add, hr, hwp, h4assoc]
    have hw100 : 100 ≤ 100 * w := by have := Nat.mul_le_mul_left 100 hw0; omega
    omega
  by_cases hgt : p + 100 < 19 * c
  · have := Nat.mul_lt_mul_of_pos_left hgt hw0; omega
  · omega

theorem gp_failed_edges_stay_in_Vp_type2 (p q r : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1)
    (he : IsGpEdgeTypeII p q r) : IsGpVertex p r := by
  rcases he with ⟨t, hsrc, _, hr_prime, hr_nqr, hr_dvd⟩
  have h2_qr : IsQR p 2 := prime_mod8_one_two_is_qr p hp hp8
  have hr_ge3 : 3 ≤ r := by
    have := hr_prime.1
    by_cases hr2 : r = 2
    · subst hr2; exact absurd h2_qr hr_nqr
    · omega
  have hc_lt : sigma4 q * q * t * t < 3 * p := hsrc.2.2
  have hx_pos : 0 < (p + sigma4 q * q * t * t) / 4 := by have := hp.1; omega
  have hr_le_x : r ≤ (p + sigma4 q * q * t * t) / 4 := Nat.le_of_dvd hx_pos hr_dvd
  exact ⟨hr_prime, hr_ge3, by omega, hr_nqr⟩

theorem gp_source_valid_shift (p q t : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1)
    (hq : IsGpVertex p q) (ht : IsGpSource p q t) :
    let c := sigma4 q * q * t * t
    c % 2 = 1 ∧ ¬ (p ∣ c) ∧ (p + c) % 4 = 0 := by
  rcases hq with ⟨hq_prime, hq3, hq_lt, _⟩
  rcases ht with ⟨ht_odd, ht_pos, hc_lt⟩
  have hq_odd : q % 2 = 1 := by
    by_cases hq2 : q % 2 = 0
    · rcases hq_prime.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
    · omega
  have ht2_mod4 : (t * t) % 4 = 1 := by
    have ht4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases ht4 with h | h <;> rw [Nat.mul_mod, h]
  have hsig_q_mod4 : (sigma4 q * q) % 4 = 3 := by
    by_cases hq4 : q % 4 = 3
    · have hs1 : sigma4 q = 1 := by unfold sigma4; split <;> omega
      rw [hs1, Nat.one_mul, hq4]
    · have hs3 : sigma4 q = 3 := by unfold sigma4; split <;> omega
      have hq4_1 : q % 4 = 1 := by omega
      rw [hs3, Nat.mul_mod, hq4_1]
  have hc_mod4 : (sigma4 q * q * t * t) % 4 = 3 := by
    have hm : sigma4 q * q * t * t = (sigma4 q * q) * (t * t) := by ac_rfl
    rw [hm, Nat.mul_mod, hsig_q_mod4, ht2_mod4]
  refine ⟨by omega, ?_, by omega⟩
  intro hdvd
  have hp9 : 9 ≤ p := by have := hp.1; omega
  have hm1 : sigma4 q * q * t * t = (sigma4 q * q) * (t * t) := by ac_rfl
  rw [hm1] at hdvd
  rcases prime_dvd_mul hp hdvd with hd_sq | hd_tt
  · rcases prime_dvd_mul hp hd_sq with hd_sig | hd_q
    · have hsig_pos : 0 < sigma4 q ∧ sigma4 q ≤ 3 := by unfold sigma4; split <;> omega
      have := Nat.le_of_dvd hsig_pos.1 hd_sig; omega
    · have := Nat.le_of_dvd (by omega : 0 < q) hd_q; omega
  · rcases prime_dvd_mul hp hd_tt with hpt | hpt <;>
      { have hple : p ≤ t := Nat.le_of_dvd ht_pos hpt
        have hp2_le : p * p ≤ t * t := Nat.mul_le_mul hple hple
        have hsig_ge1 : 1 ≤ sigma4 q * q := by unfold sigma4; split <;> omega
        have htt_le : 1 * (t * t) ≤ (sigma4 q * q) * (t * t) := Nat.mul_le_mul_right (t * t) hsig_ge1
        have h9p : 3 * p < p * p := by
          have : p * 3 < p * p := Nat.mul_lt_mul_of_pos_left (by omega : 3 < p) (by omega)
          omega
        omega }

/-- Theorem 10a: `QleastSquareTypeII p` (`>>10` §2) strictly implies `QleastSquare p` (`>>2` B) for every `p`. -/
theorem QleastSquareTypeII_implies_QleastSquare (p : Nat)
    (hII : QleastSquareTypeII p) : QleastSquare p := by
  intro ell hell_v hell_min ⟨C, hCv, hCell, hCfail, hCclosed⟩
  apply hII ell hell_v hell_min
  refine ⟨C, hCv, hCell, ?_, ?_⟩
  · intro q t hCq hsrc ⟨d, hd0, hddvd, hdmod⟩
    exact hCfail q t hCq hsrc ⟨d, hd0, hddvd, Or.inl hdmod⟩
  · intro q r hCq ⟨t, hsrc, _, hrp, hrnqr, hrdvd⟩
    exact hCclosed q r hCq ⟨t, hsrc, hCfail q t hCq hsrc, hrp, hrnqr, hrdvd⟩

/-- Theorem 10b: On every hard prime `p`, Type II source success in `G_p` automatically satisfies `11 * c <= p + 36`
    (and `19 * c <= p + 100` outside `p % 11 ∈ {7, 8, 10}`), and `QleastSquareTypeII` implies `∀ n >= 2, ES n`. -/
theorem es_all_of_Qleast_square_type2_sharp :
    (∀ p q t : Nat, IsPrime p → IsHardMod840 p → IsGpVertex p q → IsGpSource p q t →
      (GpSourceSuccessTypeII p q t ↔ (GpSourceSuccessTypeII p q t ∧ 11 * (sigma4 q * q * t * t) ≤ p + 36))) ∧
    ((∀ p : Nat, IsPrime p → IsHardMod840 p → QleastSquareTypeII p) → ∀ n : Nat, 2 ≤ n → ES n) := by
  refine ⟨?_, ?_⟩
  · intro p q t hp hh hq ht
    constructor
    · intro hsucc
      refine ⟨hsucc, ?_⟩
      rcases hsucc with ⟨d, hd0, hddvd, hdmod⟩
      rcases gp_source_valid_shift p q t hp (hard_mod840_local_residues p hh).1 hq ht
        with ⟨hc_odd, hp_nc, h4⟩
      exact type2_hard_universal_bound_11c p (sigma4 q * q * t * t) d hp hh hc_odd hp_nc h4 hd0 hddvd hdmod
    · exact fun h => h.1
  · intro hqls
    rw [es_all_iff_hard_primes_init]
    intro p hp hh
    have hp8 := (hard_mod840_local_residues p hh).1
    rcases prime_mod8_one_exists_odd_prime_qnr p hp hp8 with ⟨ell, hell_p, hell3, hell_lt, hell_nqr, hell_min⟩
    have hell_v : IsGpVertex p ell := ⟨hell_p, hell3, hell_lt, hell_nqr⟩
    have hany : ∃ q t : Nat, IsGpVertex p q ∧ IsGpSource p q t ∧ GpSourceSuccessTypeII p q t := by
      apply Classical.byContradiction
      intro hno
      apply hqls p hp hh ell hell_v hell_min
      refine ⟨IsGpVertex p, fun _ h => h, hell_v, ?_, ?_⟩
      · intro q t hq hsrc hsucc; exact hno ⟨q, t, hq, hsrc, hsucc⟩
      · intro q r _ he; exact gp_failed_edges_stay_in_Vp_type2 p q r hp hp8 he
    rcases hany with ⟨q, t, hq, ht, d, hd0, hddvd, hdmod⟩
    rcases gp_source_valid_shift p q t hp hp8 hq ht with ⟨hc_odd, hp_nc, h4⟩
    exact two_branch_sq_sound p (sigma4 q * q * t * t) d hp hc_odd hp_nc h4 hd0 hddvd (Or.inl hdmod)

/-! ### Section 3: Euler's Criterion, Gauss's Lemma, Full Quadratic Reciprocity, & Reciprocity Sign Law in Pure `Init` -/

def prod1 (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 1
  | n' + 1 => prod1 n' f * f (n' + 1)

def sum1 (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => sum1 n' f + f (n' + 1)

theorem prod1_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    prod1 n f = prod1 n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [prod1]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (n' + 1) (by omega) (by omega)]

theorem sum1_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    sum1 n f = sum1 n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sum1]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (n' + 1) (by omega) (by omega)]

theorem prod1_point_swap (n k : Nat) (g h : Nat → Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hrest : ∀ i, 1 ≤ i → i ≤ n → i ≠ k → h i = g i) :
    prod1 n h * g k = prod1 n g * h k := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [prod1]
    by_cases heq : k = n' + 1
    · subst heq
      have hcg : prod1 n' h = prod1 n' g :=
        prod1_congr n' h g (fun i h1 h2 => hrest i h1 (by omega) (by omega))
      rw [hcg]; ac_rfl
    · have hprev := ih (by omega) (fun i h1 h2 hne => hrest i h1 (by omega) hne)
      have hlast : h (n' + 1) = g (n' + 1) := hrest (n' + 1) (by omega) (by omega) (by omega)
      rw [hlast]
      calc (prod1 n' h * g (n' + 1)) * g k = (prod1 n' h * g k) * g (n' + 1) := by ac_rfl
        _ = (prod1 n' g * h k) * g (n' + 1) := by rw [hprev]
        _ = (prod1 n' g * g (n' + 1)) * h k := by ac_rfl

theorem sum1_point_swap (n k : Nat) (g h : Nat → Nat)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hrest : ∀ i, 1 ≤ i → i ≤ n → i ≠ k → h i = g i) :
    sum1 n h + g k = sum1 n g + h k := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [sum1]
    by_cases heq : k = n' + 1
    · subst heq
      have hcg : sum1 n' h = sum1 n' g :=
        sum1_congr n' h g (fun i h1 h2 => hrest i h1 (by omega) (by omega))
      rw [hcg]; omega
    · have hprev := ih (by omega) (fun i h1 h2 hne => hrest i h1 (by omega) hne)
      have hlast : h (n' + 1) = g (n' + 1) := hrest (n' + 1) (by omega) (by omega) (by omega)
      rw [hlast]; omega

theorem bij1_exists_hit_top (n : Nat) (g : Nat → Nat)
    (hbnd : ∀ i, 1 ≤ i → i ≤ n + 1 → 1 ≤ g i ∧ g i ≤ n + 1)
    (hinj : ∀ i j, 1 ≤ i → i ≤ n + 1 → 1 ≤ j → j ≤ n + 1 → g i = g j → i = j) :
    ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ g k = n + 1 := by
  cases hhit : anyLt (n + 1) (fun j => g (j + 1) == n + 1) with
  | true =>
    rw [anyLt_iff] at hhit
    rcases hhit with ⟨j, hj, hbeq⟩
    rw [beq_iff_eq] at hbeq
    exact ⟨j + 1, by omega, by omega, hbeq⟩
  | false =>
    exfalso
    let g0 := fun j : Nat => g (j + 1) - 1
    have hnot : ∀ j < n + 1, g (j + 1) ≠ n + 1 := by
      intro j hj heq
      have ht : anyLt (n + 1) (fun i => g (i + 1) == n + 1) = true := by
        rw [anyLt_iff]; exact ⟨j, hj, by simp [heq]⟩
      rw [hhit] at ht; contradiction
    have hb0 : ∀ j < n + 1, g0 j < n := by
      intro j hj
      have := hbnd (j + 1) (by omega) (by omega)
      have := hnot j hj
      dsimp only [g0]; omega
    have hi0 : ∀ i < n + 1, ∀ j < n + 1, g0 i = g0 j → i = j := by
      intro i hi j hj heq
      have hbi := hbnd (i + 1) (by omega) (by omega)
      have hbj := hbnd (j + 1) (by omega) (by omega)
      have hg_eq : g (i + 1) = g (j + 1) := by dsimp only [g0] at heq; omega
      have := hinj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) hg_eq
      omega
    have hcnt := countLt_image_of_inj n (n + 1) g0 hb0 hi0
    have hle := countLt_le_self n (fun y => anyLt (n + 1) (fun j => g0 j == y))
    omega

theorem prod1_eq_id_of_inj (n : Nat) (g : Nat → Nat)
    (hbnd : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ g i ∧ g i ≤ n)
    (hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → g i = g j → i = j) :
    prod1 n g = prod1 n (fun i => i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n' ih =>
    rcases bij1_exists_hit_top n' g hbnd hinj with ⟨k, hk1, hkn1, hgk⟩
    let g' := fun i : Nat => if i = k then g (n' + 1) else g i
    have hb' : ∀ i, 1 ≤ i → i ≤ n' → 1 ≤ g' i ∧ g' i ≤ n' := by
      intro i hi1 hin'
      dsimp only [g']
      split
      · next hik =>
        have hbn := hbnd (n' + 1) (by omega) (by omega)
        have hne : g (n' + 1) ≠ n' + 1 := by
          intro heq
          have := hinj k (n' + 1) hk1 hkn1 (by omega) (by omega) (hgk.trans heq.symm)
          omega
        omega
      · next hnik =>
        have hbi := hbnd i hi1 (by omega)
        have hne : g i ≠ n' + 1 := by
          intro heq
          have := hinj i k hi1 (by omega) hk1 hkn1 (heq.trans hgk.symm)
          exact hnik this
        omega
    have hi' : ∀ i j, 1 ≤ i → i ≤ n' → 1 ≤ j → j ≤ n' → g' i = g' j → i = j := by
      intro i j hi1 hin' hj1 hjn' heq
      dsimp only [g'] at heq
      by_cases hik : i = k <;> by_cases hjk : j = k
      · omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        have := hinj (n' + 1) j (by omega) (by omega) hj1 (by omega) heq; omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        have := hinj i (n' + 1) hi1 (by omega) (by omega) (by omega) heq; omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        exact hinj i j hi1 (by omega) hj1 (by omega) heq
    have hrec := ih g' hb' hi'
    by_cases hktop : k = n' + 1
    · have hcg : prod1 n' g' = prod1 n' g :=
        prod1_congr n' g' g (fun i _ hin' => by dsimp only [g']; have hne : i ≠ k := (by omega); simp [hne])
      have hgn : g (n' + 1) = n' + 1 := Eq.trans (congrArg g hktop.symm) hgk
      simp only [prod1]
      rw [← hcg, hrec, hgn]
    · have hsw := prod1_point_swap n' k g g' hk1 (by omega)
        (fun i _ _ hne => by dsimp only [g']; simp [hne])
      have hg'k : g' k = g (n' + 1) := by dsimp only [g']; simp
      rw [hgk, hg'k, hrec] at hsw
      simp only [prod1]
      exact hsw.symm

theorem sum1_eq_id_of_inj (n : Nat) (g : Nat → Nat)
    (hbnd : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ g i ∧ g i ≤ n)
    (hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → g i = g j → i = j) :
    sum1 n g = sum1 n (fun i => i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n' ih =>
    rcases bij1_exists_hit_top n' g hbnd hinj with ⟨k, hk1, hkn1, hgk⟩
    let g' := fun i : Nat => if i = k then g (n' + 1) else g i
    have hb' : ∀ i, 1 ≤ i → i ≤ n' → 1 ≤ g' i ∧ g' i ≤ n' := by
      intro i hi1 hin'; dsimp only [g']; split
      · next hik =>
        have hbn := hbnd (n' + 1) (by omega) (by omega)
        have hne : g (n' + 1) ≠ n' + 1 := by
          intro heq; have := hinj k (n' + 1) hk1 hkn1 (by omega) (by omega) (hgk.trans heq.symm); omega
        omega
      · next hnik =>
        have hbi := hbnd i hi1 (by omega)
        have hne : g i ≠ n' + 1 := by
          intro heq; have := hinj i k hi1 (by omega) hk1 hkn1 (heq.trans hgk.symm); exact hnik this
        omega
    have hi' : ∀ i j, 1 ≤ i → i ≤ n' → 1 ≤ j → j ≤ n' → g' i = g' j → i = j := by
      intro i j hi1 hin' hj1 hjn' heq; dsimp only [g'] at heq
      by_cases hik : i = k <;> by_cases hjk : j = k
      · omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        have := hinj (n' + 1) j (by omega) (by omega) hj1 (by omega) heq; omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        have := hinj i (n' + 1) hi1 (by omega) (by omega) (by omega) heq; omega
      · simp only [hik, ↓reduceIte, hjk] at heq
        exact hinj i j hi1 (by omega) hj1 (by omega) heq
    have hrec := ih g' hb' hi'
    by_cases hktop : k = n' + 1
    · have hcg : sum1 n' g' = sum1 n' g :=
        sum1_congr n' g' g (fun i _ hin' => by dsimp only [g']; have hne : i ≠ k := (by omega); simp [hne])
      have hgn : g (n' + 1) = n' + 1 := Eq.trans (congrArg g hktop.symm) hgk
      simp only [sum1]; rw [← hcg, hrec, hgn]
    · have hsw := sum1_point_swap n' k g g' hk1 (by omega)
        (fun i _ _ hne => by dsimp only [g']; simp [hne])
      have hg'k : g' k = g (n' + 1) := by dsimp only [g']; simp
      rw [hgk, hg'k, hrec] at hsw
      simp only [sum1]; exact hsw.symm

theorem prod1_id_not_dvd_prime (p n : Nat) (hp : IsPrime p) (hnp : n < p) :
    ¬ (p ∣ prod1 n (fun i => i)) := by
  induction n with
  | zero =>
    simp only [prod1]
    intro hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
  | succ n' ih =>
    simp only [prod1]
    intro hd
    rcases prime_dvd_mul hp hd with h1 | h2
    · exact ih (by omega) h1
    · have := Nat.le_of_dvd (by omega) h2; omega

theorem mul_pred_add_self (p B : Nat) (hp1 : 1 ≤ p) : (p - 1) * B + B = p * B := by
  have h1 : (p - 1) + 1 = p := by omega
  calc (p - 1) * B + B = (p - 1) * B + 1 * B := by rw [Nat.one_mul]
    _ = ((p - 1) + 1) * B := by rw [← Nat.add_mul]
    _ = p * B := by rw [h1]

theorem pred_sq_mod_one (p : Nat) (hp3 : 3 ≤ p) : ((p - 1) * (p - 1)) % p = 1 := by
  have hid : (p - 1) * (p - 1) = 1 + (p - 2) * p := by
    have hp2 : (p - 2) + 1 = p - 1 := by omega
    have h1 : (p - 1) * (p - 1) = (p - 1) * ((p - 2) + 1) := by rw [hp2]
    rw [h1, Nat.mul_add, Nat.mul_one]
    have h2 := mul_pred_add_self p (p - 2) (by omega)
    have h3 : p * (p - 2) = (p - 2) * p := Nat.mul_comm _ _
    omega
  rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- Gauss's Lemma functions (`gaussMu p a` counts `1 <= x <= (p-1)/2` with `(a * x) % p > (p-1)/2`). -/
def gaussEps (p a x : Nat) : Nat :=
  if (p - 1) / 2 < (a * x) % p then 1 else 0

def gaussRbar (p a x : Nat) : Nat :=
  if (p - 1) / 2 < (a * x) % p then p - (a * x) % p else (a * x) % p

def gaussMu (p a : Nat) : Nat :=
  sum1 ((p - 1) / 2) (gaussEps p a)

theorem gaussRbar_bij (p a : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1) (ha0 : 0 < a) (hap : a < p) :
    (∀ x, 1 ≤ x → x ≤ (p - 1) / 2 → 1 ≤ gaussRbar p a x ∧ gaussRbar p a x ≤ (p - 1) / 2) ∧
    (∀ x y, 1 ≤ x → x ≤ (p - 1) / 2 → 1 ≤ y → y ≤ (p - 1) / 2 → gaussRbar p a x = gaussRbar p a y → x = y) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hr_pos : ∀ x, 1 ≤ x → x ≤ (p - 1) / 2 → 0 < (a * x) % p ∧ (a * x) % p < p := by
    intro x hx1 hxh
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_cases h0 : (a * x) % p = 0
    · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpa | hpx
      · have := Nat.le_of_dvd ha0 hpa; omega
      · have := Nat.le_of_dvd hx1 hpx; omega
    · omega
  refine ⟨?_, ?_⟩
  · intro x hx1 hxh
    rcases hr_pos x hx1 hxh with ⟨hr0, hrlt⟩
    unfold gaussRbar; split <;> omega
  · intro x y hx1 hxh hy1 hyh heq
    rcases hr_pos x hx1 hxh with ⟨hrx0, hrxlt⟩
    rcases hr_pos y hy1 hyh with ⟨hry0, hrylt⟩
    unfold gaussRbar at heq
    by_cases hxgt : (p - 1) / 2 < (a * x) % p <;> by_cases hygt : (p - 1) / 2 < (a * y) % p
    · simp only [hxgt, ↓reduceIte, hygt] at heq
      exact mod_mul_cancel_left p a x y hp ha0 hap (by omega) (by omega) (by omega)
    · simp only [hxgt, ↓reduceIte, hygt] at heq
      exfalso
      have hsum : (a * x) % p + (a * y) % p = p := by omega
      have hmod0 : (a * (x + y)) % p = 0 := by
        rw [Nat.mul_add, Nat.add_mod, hsum, Nat.mod_self]
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hmod0) with hpa | hpxy
      · have := Nat.le_of_dvd ha0 hpa; omega
      · have := Nat.le_of_dvd (by omega : 0 < x + y) hpxy; omega
    · simp only [hxgt, ↓reduceIte, hygt] at heq
      exfalso
      have hsum : (a * x) % p + (a * y) % p = p := by omega
      have hmod0 : (a * (x + y)) % p = 0 := by
        rw [Nat.mul_add, Nat.add_mod, hsum, Nat.mod_self]
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero hmod0) with hpa | hpxy
      · have := Nat.le_of_dvd ha0 hpa; omega
      · have := Nat.le_of_dvd (by omega : 0 < x + y) hpxy; omega
    · simp only [hxgt, ↓reduceIte, hygt] at heq
      exact mod_mul_cancel_left p a x y hp ha0 hap (by omega) (by omega) heq

theorem gauss_pow_half_eq (p a : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1) (ha0 : 0 < a) (hap : a < p) :
    (a ^ ((p - 1) / 2)) % p = if (gaussMu p a) % 2 = 0 then 1 else p - 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let P := (p - 1) / 2
  have hneg_mul : ∀ r : Nat, 0 < r → r < p → ((p - 1) * (p - r)) % p = r := by
    intro r hr0 hrp
    have hid : (p - 1) * (p - r) = r + (p - r - 1) * p := by
      have hpr1 : (p - r - 1) + 1 = p - r := by omega
      have h1 : (p - 1) * (p - r) = (p - 1) * ((p - r - 1) + 1) := by rw [hpr1]
      rw [h1, Nat.mul_add, Nat.mul_one]
      have h2 := mul_pred_add_self p (p - r - 1) (by omega)
      have h3 : p * (p - r - 1) = (p - r - 1) * p := Nat.mul_comm _ _
      omega
    rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
  have hstep : ∀ k ≤ P,
      ((a ^ k) * prod1 k (fun i => i)) % p =
      ((if (sum1 k (gaussEps p a)) % 2 = 0 then 1 else p - 1) * prod1 k (gaussRbar p a)) % p := by
    intro k hkP
    induction k with
    | zero => simp [prod1, sum1]
    | succ k' ih =>
      have hprev := ih (by omega)
      have hpow : a ^ (k' + 1) * prod1 (k' + 1) (fun i => i) =
          (a ^ k' * prod1 k' (fun i => i)) * (a * (k' + 1)) := by
        simp only [prod1, Nat.pow_succ]; ac_rfl
      rw [hpow, Nat.mul_mod, hprev, ← Nat.mul_mod]
      simp only [prod1, sum1]
      let s0 := if (sum1 k' (gaussEps p a)) % 2 = 0 then 1 else p - 1
      let r := (a * (k' + 1)) % p
      have hr0 : 0 < r := by
        by_cases h0 : r = 0
        · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpa | hpk
          · have := Nat.le_of_dvd ha0 hpa; omega
          · have := Nat.le_of_dvd (by omega : 0 < k' + 1) hpk; omega
        · omega
      have hrp : r < p := Nat.mod_lt _ (by omega)
      have hl_mod : ((s0 * prod1 k' (gaussRbar p a)) * (a * (k' + 1))) % p =
          (prod1 k' (gaussRbar p a) * ((s0 * r) % p)) % p := by
        have h1 : (s0 * prod1 k' (gaussRbar p a)) * (a * (k' + 1)) =
            prod1 k' (gaussRbar p a) * (s0 * (a * (k' + 1))) := by ac_rfl
        rw [h1]
        have ha1 : (s0 * (a * (k' + 1))) % p = (s0 * r) % p := by
          dsimp only [r]
          rw [Nat.mul_mod s0 (a * (k' + 1)) p, Nat.mul_mod s0 ((a * (k' + 1)) % p) p, Nat.mod_mod]
        rw [Nat.mul_mod (prod1 k' (gaussRbar p a)) (s0 * (a * (k' + 1))) p, ha1,
            Nat.mul_mod (prod1 k' (gaussRbar p a)) ((s0 * r) % p) p, Nat.mod_mod]
      rw [hl_mod]
      let s1 := if (sum1 k' (gaussEps p a) + gaussEps p a (k' + 1)) % 2 = 0 then 1 else p - 1
      have hr_mod : (s1 * (prod1 k' (gaussRbar p a) * gaussRbar p a (k' + 1))) % p =
          (prod1 k' (gaussRbar p a) * ((s1 * gaussRbar p a (k' + 1)) % p)) % p := by
        have h1 : s1 * (prod1 k' (gaussRbar p a) * gaussRbar p a (k' + 1)) =
            prod1 k' (gaussRbar p a) * (s1 * gaussRbar p a (k' + 1)) := by ac_rfl
        rw [h1, Nat.mul_mod (prod1 k' (gaussRbar p a)) (s1 * gaussRbar p a (k' + 1)) p,
            Nat.mul_mod (prod1 k' (gaussRbar p a)) ((s1 * gaussRbar p a (k' + 1)) % p) p, Nat.mod_mod]
      change (prod1 k' (gaussRbar p a) * ((s0 * r) % p)) % p =
        (s1 * (prod1 k' (gaussRbar p a) * gaussRbar p a (k' + 1))) % p
      rw [hr_mod]
      have hmid : (s0 * r) % p = (s1 * gaussRbar p a (k' + 1)) % p := by
        dsimp only [s0, s1]
        unfold gaussEps gaussRbar
        change ( (if sum1 k' (gaussEps p a) % 2 = 0 then 1 else p - 1) * r ) % p =
          ( (if (sum1 k' (gaussEps p a) + (if P < r then 1 else 0)) % 2 = 0 then 1 else p - 1) *
            (if P < r then p - r else r) ) % p
        by_cases hgt : P < r <;> by_cases hev : sum1 k' (gaussEps p a) % 2 = 0
        · have hodd : (sum1 k' (gaussEps p a) + 1) % 2 ≠ 0 := by omega
          simp only [hgt, ↓reduceIte, hev, hodd, Nat.one_mul, Nat.mod_eq_of_lt hrp]
          exact (hneg_mul r hr0 hrp).symm
        · have hev2 : (sum1 k' (gaussEps p a) + 1) % 2 = 0 := by omega
          simp only [hgt, ↓reduceIte, hev, hev2, Nat.one_mul]
          have hid2 : (p - 1) * r = (p - r) + (r - 1) * p := by
            have hr1 : (r - 1) + 1 = r := by omega
            have h1 : (p - 1) * r = (p - 1) * ((r - 1) + 1) := by rw [hr1]
            rw [h1, Nat.mul_add, Nat.mul_one]
            have h2 := mul_pred_add_self p (r - 1) (by omega)
            have h3 : p * (r - 1) = (r - 1) * p := Nat.mul_comm _ _
            omega
          rw [hid2, Nat.add_mul_mod_self_right]
        · simp [hgt, hev]
        · have hodd2 : sum1 k' (gaussEps p a) % 2 ≠ 0 := hev
          simp [hgt, hodd2]
      rw [hmid]
  have hP := hstep P (Nat.le_refl P)
  rcases gaussRbar_bij p a hp hp_odd ha0 hap with ⟨hbnd, hinj⟩
  have hprod_eq := prod1_eq_id_of_inj P (gaussRbar p a) hbnd hinj
  rw [hprod_eq] at hP
  let F := (prod1 P (fun i => i)) % p
  have hF0 : 0 < F := by
    by_cases h0 : F = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) (prod1_id_not_dvd_prime p P hp (by dsimp only [P]; omega))
    · omega
  have hFp : F < p := Nat.mod_lt _ (by omega)
  have hcancel : (F * ((a ^ P) % p)) % p = (F * (if (gaussMu p a) % 2 = 0 then 1 else p - 1)) % p := by
    have hl : (F * ((a ^ P) % p)) % p = ((a ^ P) * prod1 P (fun i => i)) % p := by
      dsimp only [F]
      rw [← Nat.mul_mod, Nat.mul_comm]
    have hr : (F * (if (gaussMu p a) % 2 = 0 then 1 else p - 1)) % p =
        ((if (gaussMu p a) % 2 = 0 then 1 else p - 1) * prod1 P (fun i => i)) % p := by
      dsimp only [F]
      have hs_lt : (if (gaussMu p a) % 2 = 0 then 1 else p - 1) < p := by split <;> omega
      rw [Nat.mul_comm F, ← Nat.mod_eq_of_lt hs_lt, ← Nat.mul_mod]
      rw [Nat.mod_eq_of_lt hs_lt]
    rw [hl, hr]; unfold gaussMu; exact hP
  have rhs_lt : (if (gaussMu p a) % 2 = 0 then 1 else p - 1) < p := by split <;> omega
  exact mod_mul_cancel_left p F ((a ^ P) % p) (if (gaussMu p a) % 2 = 0 then 1 else p - 1)
    hp hF0 hFp (Nat.mod_lt _ (by omega)) rhs_lt hcancel

def natMin (a b : Nat) : Nat := if a ≤ b then a else b

/-- Pairing product on `1 .. n` along an involution `inv : 1..n -> 1..n` via `natMin x (inv x) <= k`. -/
theorem prod1_involution_step (n k : Nat) (inv : Nat → Nat)
    (hkn : k + 1 ≤ n)
    (hbnd : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ inv x ∧ inv x ≤ n)
    (hinv : ∀ x, 1 ≤ x → x ≤ n → inv (inv x) = x) :
    prod1 n (fun x => if natMin x (inv x) ≤ k + 1 then x else 1) =
      if k + 1 < inv (k + 1) then
        prod1 n (fun x => if natMin x (inv x) ≤ k then x else 1) * ((k + 1) * inv (k + 1))
      else if inv (k + 1) = k + 1 then
        prod1 n (fun x => if natMin x (inv x) ≤ k then x else 1) * (k + 1)
      else prod1 n (fun x => if natMin x (inv x) ≤ k then x else 1) := by
  let fk := fun x : Nat => if natMin x (inv x) ≤ k then x else 1
  let fk1 := fun x : Nat => if natMin x (inv x) ≤ k + 1 then x else 1
  have hk1_ge1 : 1 ≤ k + 1 := by omega
  have hbk1 := hbnd (k + 1) hk1_ge1 hkn
  have hik1 := hinv (k + 1) hk1_ge1 hkn
  by_cases hlt : k + 1 < inv (k + 1)
  · simp only [hlt, ↓reduceIte]
    let fmid := fun x : Nat => if x = k + 1 then k + 1 else fk x
    have hsw1 := prod1_point_swap n (k + 1) fk fmid hk1_ge1 hkn
      (fun i _ _ hne => by dsimp only [fmid]; simp [hne])
    have hfk_at : fk (k + 1) = 1 := by
      dsimp only [fk, natMin]
      have h1 : k + 1 ≤ inv (k + 1) := by omega
      have h2 : ¬ (k + 1 ≤ k) := by omega
      simp [h1, h2]
    have hfmid_at : fmid (k + 1) = k + 1 := by dsimp only [fmid]; simp
    rw [hfk_at, hfmid_at, Nat.mul_one] at hsw1
    let y := inv (k + 1)
    have hy1 : 1 ≤ y := hbk1.1
    have hyn : y ≤ n := hbk1.2
    have hy_ne : y ≠ k + 1 := by dsimp only [y]; omega
    have hsw2 := prod1_point_swap n y fmid fk1 hy1 hyn
      (by
        intro i hi1 hin hine
        by_cases hik : i = k + 1
        · subst hik
          dsimp only [fk1, fmid, natMin]
          have h1 : k + 1 ≤ inv (k + 1) := by omega
          simp [h1]
        · dsimp only [fk1, fmid, fk]
          simp only [hik, ↓reduceIte]
          have hne_min : natMin i (inv i) ≠ k + 1 := by
            intro hmeq
            unfold natMin at hmeq
            by_cases hle_i : i ≤ inv i
            · simp only [hle_i, ↓reduceIte] at hmeq; exact hik hmeq
            · simp only [hle_i, ↓reduceIte] at hmeq
              have := hinv i hi1 hin; rw [hmeq] at this; exact hine this.symm
          by_cases hm_le : natMin i (inv i) ≤ k
          · have hm_le1 : natMin i (inv i) ≤ k + 1 := by omega
            simp [hm_le, hm_le1]
          · have hm_nle1 : ¬ (natMin i (inv i) ≤ k + 1) := by omega
            simp [hm_le, hm_nle1])
    have hfmid_y : fmid y = 1 := by
      dsimp only [fmid, fk, natMin]
      have hiy : inv y = k + 1 := hik1
      have hnle : ¬ (y ≤ k + 1) := by dsimp only [y]; omega
      have hnlek : ¬ (k + 1 ≤ k) := by omega
      simp [hy_ne, hiy, hnle, hnlek]
    have hfk1_y : fk1 y = y := by
      dsimp only [fk1, natMin]
      have hiy : inv y = k + 1 := hik1
      have hnle : ¬ (y ≤ k + 1) := by dsimp only [y]; omega
      simp [hiy, hnle]
    rw [hfmid_y, hfk1_y, Nat.mul_one, hsw1] at hsw2
    dsimp only [fk, fk1, y] at hsw2 ⊢
    rw [hsw2]; ac_rfl
  · by_cases heq : inv (k + 1) = k + 1
    · simp only [hlt, ↓reduceIte]
      have hcond_eq : (inv (k + 1) = k + 1) := heq
      simp only [hcond_eq, ↓reduceIte]
      have hsw := prod1_point_swap n (k + 1) fk fk1 hk1_ge1 hkn
        (by
          intro i hi1 hin hik
          dsimp only [fk1, fk]
          have hne_min : natMin i (inv i) ≠ k + 1 := by
            intro hmeq
            unfold natMin at hmeq
            by_cases hle_i : i ≤ inv i
            · simp only [hle_i, ↓reduceIte] at hmeq; exact hik hmeq
            · simp only [hle_i, ↓reduceIte] at hmeq
              have := hinv i hi1 hin; rw [hmeq, heq] at this; exact hik this.symm
          by_cases hm_le : natMin i (inv i) ≤ k
          · have hm_le1 : natMin i (inv i) ≤ k + 1 := by omega
            simp [hm_le, hm_le1]
          · have hm_nle1 : ¬ (natMin i (inv i) ≤ k + 1) := by omega
            simp [hm_le, hm_nle1])
      have hfk_at : fk (k + 1) = 1 := by
        dsimp only [fk, natMin]; rw [heq]
        have h2 : ¬ (k + 1 ≤ k) := by omega
        simp [h2]
      have hfk1_at : fk1 (k + 1) = k + 1 := by
        dsimp only [fk1, natMin]; rw [heq]; simp
      rw [hfk_at, hfk1_at, Nat.mul_one] at hsw
      exact hsw
    · simp only [hlt, ↓reduceIte, heq]
      apply prod1_congr
      intro i hi1 hin
      have hne_min : natMin i (inv i) ≠ k + 1 := by
        intro hmeq
        unfold natMin at hmeq
        by_cases hle_i : i ≤ inv i
        · simp only [hle_i, ↓reduceIte] at hmeq; subst hmeq; omega
        · simp only [hle_i, ↓reduceIte] at hmeq
          have := hinv i hi1 hin; rw [hmeq] at this; subst this; omega
      by_cases hm_le : natMin i (inv i) ≤ k
      · have hm_le1 : natMin i (inv i) ≤ k + 1 := by omega
        simp [hm_le, hm_le1]
      · have hm_nle1 : ¬ (natMin i (inv i) ≤ k + 1) := by omega
        simp [hm_le, hm_nle1]

/-- Wilson's Theorem in pure `Init`: `(p - 1)! % p = p - 1` for every odd prime `p`. -/
theorem wilson_theorem_init (p : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    (prod1 (p - 1) (fun x => x)) % p = p - 1 := by
  let inv := fun x : Nat => modInv p x
  have hbnd : ∀ x, 1 ≤ x → x ≤ p - 1 → 1 ≤ inv x ∧ inv x ≤ p - 1 := by
    intro x hx1 hxp
    rcases modInv_spec p x hp (by omega) (by omega) with ⟨h0, hlt, _⟩
    dsimp only [inv]; exact ⟨by omega, by omega⟩
  have hinv : ∀ x, 1 ≤ x → x ≤ p - 1 → inv (inv x) = x := by
    intro x hx1 hxp
    dsimp only [inv]; exact modInv_involutive p x hp (by omega) (by omega)
  let F := fun m : Nat => prod1 (p - 1) (fun x => if natMin x (inv x) ≤ m then x else 1)
  have hF_mod : ∀ k ≤ p - 1, (F k) % p = if k = p - 1 then p - 1 else 1 := by
    intro k hkp
    induction k with
    | zero =>
      have hF0 : F 0 = prod1 (p - 1) (fun _ => 1) := by
        apply prod1_congr; intro x hx1 hxp
        rcases hbnd x hx1 hxp with ⟨hi1, _⟩
        have : ¬ (natMin x (inv x) ≤ 0) := by unfold natMin; split <;> omega
        simp [this]
      have hones : ∀ m, prod1 m (fun _ => 1) = 1 := by
        intro m; induction m with | zero => rfl | succ m' ih => simp [prod1, ih]
      rw [hF0, hones]
      have hne : (0 : Nat) ≠ p - 1 := by omega
      simp [hne, Nat.mod_eq_of_lt (by omega : 1 < p)]
    | succ k' ih =>
      have hprev := ih (by omega)
      have hk'_ne : k' ≠ p - 1 := by omega
      simp only [hk'_ne, ↓reduceIte] at hprev
      have hst := prod1_involution_step (p - 1) k' inv hkp hbnd hinv
      dsimp only [F] at hprev ⊢
      rw [hst]
      by_cases hlt : k' + 1 < inv (k' + 1)
      · have hne_top : k' + 1 ≠ p - 1 := by
          rcases hbnd (k' + 1) (by omega) hkp with ⟨_, hhi⟩; omega
        simp only [hlt, ↓reduceIte, hne_top]
        rcases modInv_spec p (k' + 1) hp (by omega) (by omega) with ⟨_, _, hmul1⟩
        dsimp only [inv]; rw [Nat.mul_mod, hprev, hmul1, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < p)]
      · by_cases heq : inv (k' + 1) = k' + 1
        · simp only [hlt, ↓reduceIte]
          simp only [heq, ↓reduceIte]
          rcases modInv_fixed_iff p (k' + 1) hp (by omega) (by omega) heq with h1 | htop
          · have hne_top : k' + 1 ≠ p - 1 := by omega
            simp only [hne_top, ↓reduceIte]
            rw [h1, Nat.mul_one, hprev]
          · simp only [htop, ↓reduceIte]
            rw [Nat.mul_mod, hprev, Nat.one_mul, Nat.mod_mod,
                Nat.mod_eq_of_lt (by omega : p - 1 < p)]
        · have hne_top : k' + 1 ≠ p - 1 := by
            intro htop
            have hfix_pm1 : inv (p - 1) = p - 1 := by
              rcases modInv_spec p (p - 1) hp (by omega) (by omega) with ⟨_, hlt_i, hmi⟩
              have hsq := pred_sq_mod_one p hp3
              exact mod_mul_cancel_left p (p - 1) (inv (p - 1)) (p - 1) hp (by omega) (by omega) hlt_i (by omega) (hmi.trans hsq.symm)
            rw [htop] at heq; exact heq hfix_pm1
          simp only [hlt, ↓reduceIte, heq, hne_top]
          exact hprev
  have htop := hF_mod (p - 1) (Nat.le_refl _)
  simp only [↓reduceIte] at htop
  have hF_full : F (p - 1) = prod1 (p - 1) (fun x => x) := by
    apply prod1_congr; intro x _ hxp
    have : natMin x (inv x) ≤ p - 1 := by unfold natMin; split <;> omega
    simp [this]
  rw [← hF_full]; exact htop

/-- Theorem 11 & 13: Euler's Criterion and Gauss's Lemma in Pure `Init` —
    For every odd prime `p` and `0 < a < p`:
      `IsQR p a ↔ (a ^ ((p - 1) / 2)) % p = 1`,
      `¬ IsQR p a ↔ (a ^ ((p - 1) / 2)) % p = p - 1`, and
      `IsQR p a ↔ (gaussMu p a) % 2 = 0`. -/
theorem euler_criterion_and_gauss_lemma_init (p a : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (ha0 : 0 < a) (hap : a < p) :
    (IsQR p a ↔ (a ^ ((p - 1) / 2)) % p = 1) ∧
    (¬ IsQR p a ↔ (a ^ ((p - 1) / 2)) % p = p - 1) ∧
    (IsQR p a ↔ (gaussMu p a) % 2 = 0) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let P := (p - 1) / 2
  have hg := gauss_pow_half_eq p a hp hp_odd ha0 hap
  have h_qr_to_one : IsQR p a → (a ^ ((p - 1) / 2)) % p = 1 := by
    rintro ⟨r, hrp, hrsq⟩
    rw [Nat.mod_eq_of_lt hap] at hrsq
    have hr0 : 0 < r := by
      by_cases h0 : r = 0
      · subst h0; simp at hrsq; omega
      · omega
    have hrg := gauss_pow_half_eq p r hp hp_odd hr0 hrp
    have hr_sq_pow : ((r * r) ^ P) % p = 1 := by
      have h2P : (r * r) ^ P = (r ^ P) * (r ^ P) := by
        induction P with
        | zero => simp
        | succ m ih => rw [Nat.pow_succ, Nat.pow_succ, ih]; ac_rfl
      rw [h2P, Nat.mul_mod]
      dsimp only [P]; rw [hrg]
      by_cases hev : (gaussMu p r) % 2 = 0
      · simp [hev, Nat.mod_eq_of_lt (by omega : 1 < p)]
      · simp [hev, pred_sq_mod_one p hp3]
    have hpow_mod : ∀ m : Nat, (((r * r) % p) ^ m) % p = ((r * r) ^ m) % p := by
      intro m; induction m with
      | zero => simp
      | succ m' ih =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_mod ((r * r) ^ m'), Nat.mod_mod, ← Nat.mul_mod]
    rw [← hrsq, hpow_mod ((p - 1) / 2)]; exact hr_sq_pow
  have h_nqr_to_pm1 : ¬ IsQR p a → (a ^ ((p - 1) / 2)) % p = p - 1 := by
    intro hnqr
    let inva := fun x : Nat => (a * modInv p x) % p
    have hbnd : ∀ x, 1 ≤ x → x ≤ p - 1 → 1 ≤ inva x ∧ inva x ≤ p - 1 := by
      intro x hx1 hxp
      rcases modInv_spec p x hp (by omega) (by omega) with ⟨hi0, hip, _⟩
      have hpos : 0 < inva x := by
        by_cases h0 : inva x = 0
        · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hpa | hpi
          · have := Nat.le_of_dvd ha0 hpa; omega
          · have := Nat.le_of_dvd hi0 hpi; omega
        · omega
      have hlt : inva x < p := Nat.mod_lt _ (by omega)
      exact ⟨by omega, by omega⟩
    have hprod_a : ∀ x, 1 ≤ x → x ≤ p - 1 → (x * inva x) % p = a := by
      intro x hx1 hxp
      rcases modInv_spec p x hp (by omega) (by omega) with ⟨_, _, hxi⟩
      dsimp only [inva]
      rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod]
      have hm : x * (a * modInv p x) = a * (x * modInv p x) := by ac_rfl
      rw [hm, Nat.mul_mod, hxi, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hap]
    have hinv : ∀ x, 1 ≤ x → x ≤ p - 1 → inva (inva x) = x := by
      intro x hx1 hxp
      rcases hbnd x hx1 hxp with ⟨hy1, hyp⟩
      have h1 := hprod_a x hx1 hxp
      have h2 := hprod_a (inva x) hy1 hyp
      rw [Nat.mul_comm] at h1
      exact mod_mul_cancel_left p (inva x) (inva (inva x)) x hp (by omega) (by omega)
        (Nat.mod_lt _ (by omega)) (by omega) (h2.trans h1.symm)
    have hnofix : ∀ x, 1 ≤ x → x ≤ p - 1 → inva x ≠ x := by
      intro x hx1 hxp heq
      have hsq := hprod_a x hx1 hxp
      rw [heq] at hsq
      exact hnqr ⟨x, by omega, by rw [hsq, Nat.mod_eq_of_lt hap]⟩
    let F := fun m : Nat => prod1 (p - 1) (fun x => if natMin x (inva x) ≤ m then x else 1)
    let cnt := fun m : Nat => countLt (m + 1) (fun x => decide (0 < x) && decide (x < p) && decide (x < inva x))
    have hF_pow : ∀ k ≤ p - 1, (F k) % p = (a ^ (cnt k)) % p := by
      intro k hkp
      induction k with
      | zero =>
        have hF0 : F 0 = prod1 (p - 1) (fun _ => 1) := by
          apply prod1_congr; intro x hx1 hxp
          rcases hbnd x hx1 hxp with ⟨hi1, _⟩
          have : ¬ (natMin x (inva x) ≤ 0) := by unfold natMin; split <;> omega
          simp [this]
        have hones : ∀ m, prod1 m (fun _ => 1) = 1 := by
          intro m; induction m with | zero => rfl | succ m' ih => simp [prod1, ih]
        have hcnt0 : cnt 0 = 0 := by dsimp only [cnt]; simp [countLt]
        rw [hF0, hones, hcnt0]; simp
      | succ k' ih =>
        have hprev := ih (by omega)
        have hst := prod1_involution_step (p - 1) k' inva hkp hbnd hinv
        dsimp only [F] at hprev ⊢
        rw [hst]
        have hcnt_step : cnt (k' + 1) = cnt k' + (if k' + 1 < inva (k' + 1) then 1 else 0) := by
          dsimp only [cnt]; simp only [countLt]
          have h1 : 0 < k' + 1 := by omega
          have h2 : k' + 1 < p := by omega
          by_cases hlt : k' + 1 < inva (k' + 1) <;> simp [h1, h2, hlt]
        by_cases hlt : k' + 1 < inva (k' + 1)
        · simp only [hlt, ↓reduceIte] at hcnt_step ⊢
          rw [hcnt_step, Nat.pow_succ, Nat.mul_mod, hprev, hprod_a (k' + 1) (by omega) hkp]
          rw [Nat.mul_mod (a ^ cnt k') a p, Nat.mul_mod (a ^ cnt k' % p) a p, Nat.mod_mod]
        · have hne : inva (k' + 1) ≠ k' + 1 := hnofix (k' + 1) (by omega) hkp
          simp only [hlt, ↓reduceIte, hne] at hcnt_step ⊢
          rw [hcnt_step, Nat.add_zero]; exact hprev
    have htop := hF_pow (p - 1) (Nat.le_refl _)
    have hF_full : F (p - 1) = prod1 (p - 1) (fun x => x) := by
      apply prod1_congr; intro x _ hxp
      have : natMin x (inva x) ≤ p - 1 := by unfold natMin; split <;> omega
      simp [this]
    let Qpred := fun x : Nat => decide (0 < x) && decide (x < p)
    have hcnt_eq : cnt (p - 1) = countLt p (fun x => Qpred x && decide (x < inva x)) := by
      dsimp only [cnt]
      have hp1 : p - 1 + 1 = p := by omega
      rw [hp1]
    have htri := countLt_trichotomy p Qpred inva
    have hhalves := countLt_involution_halves_eq p Qpred inva
      (fun x _ hQx => by
        simp only [Qpred, Bool.and_eq_true, decide_eq_true_eq] at hQx
        have := hbnd x (by omega) (by omega); omega)
      (fun x _ hQx => by
        simp only [Qpred, Bool.and_eq_true, decide_eq_true_eq] at hQx
        rcases hbnd x (by omega) (by omega) with ⟨h1, h2⟩
        simp [Qpred, show 0 < inva x by omega, show inva x < p by omega])
      (fun x _ hQx => by
        simp only [Qpred, Bool.and_eq_true, decide_eq_true_eq] at hQx
        exact hinv x (by omega) (by omega))
    have hfix0 : countLt p (fun x => Qpred x && decide (inva x = x)) = 0 := by
      rw [← countLt_false p]; apply countLt_congr; intro x _
      by_cases hQx : Qpred x = true
      · rw [hQx, Bool.true_and]
        simp only [Qpred, Bool.and_eq_true, decide_eq_true_eq] at hQx
        have := hnofix x (by omega) (by omega)
        simp [this]
      · cases hq : Qpred x <;> simp_all
    have hQ_tot : countLt p Qpred = p - 1 := by
      have hcg : countLt p Qpred = countLt p (fun x => decide (0 < x)) :=
        countLt_congr p _ _ (fun x hxp => by simp [Qpred, hxp])
      rw [hcg, countLt_pos_of_gt_one]
    have hcnt_P : cnt (p - 1) = (p - 1) / 2 := by omega
    rw [hF_full, hcnt_P, wilson_theorem_init p hp hp3] at htop
    exact htop.symm
  refine ⟨⟨h_qr_to_one, ?_⟩, ⟨h_nqr_to_pm1, ?_⟩, ?_⟩
  · intro h1
    by_cases hqr : IsQR p a
    · exact hqr
    · have h2 := h_nqr_to_pm1 hqr; omega
  · intro hpm1 hqr
    have h2 := h_qr_to_one hqr; omega
  · constructor
    · intro hqr
      have h1 := h_qr_to_one hqr
      rw [hg] at h1
      by_cases hev : (gaussMu p a) % 2 = 0
      · exact hev
      · simp [hev] at h1; omega
    · intro hev
      by_cases hqr : IsQR p a
      · exact hqr
      · have hpm1 := h_nqr_to_pm1 hqr
        rw [hg] at hpm1; simp [hev] at hpm1; omega

/-- Theorem 12: First Supplementary Law (`IsQR r (r - 1) <-> r % 4 = 1`) and
    Non-Residue Product Law (`~IsQR r a -> ~IsQR r b -> IsQR r ((a * b) % r)`) in Pure `Init`. -/
theorem first_supplementary_and_nonqr_mul_init (r : Nat) (hr : IsPrime r) (hr3 : 3 ≤ r) :
    (IsQR r (r - 1) ↔ r % 4 = 1) ∧
    (∀ a b : Nat, 0 < a → a < r → 0 < b → b < r → ¬ IsQR r a → ¬ IsQR r b → IsQR r ((a * b) % r)) := by
  have hr_odd : r % 2 = 1 := by
    by_cases hr2 : r % 2 = 0
    · rcases hr.2 2 ⟨r / 2, by omega⟩ with h | h <;> omega
    · omega
  let R := (r - 1) / 2
  have hpm1_sq := pred_sq_mod_one r hr3
  have hpm1_pow : ∀ m : Nat, ((r - 1) ^ m) % r = if m % 2 = 0 then 1 else r - 1 := by
    intro m; induction m with
    | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < r)]
    | succ m' ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
      by_cases hev : m' % 2 = 0
      · have hodd : (m' + 1) % 2 ≠ 0 := by omega
        simp [hev, hodd, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
      · have hev2 : (m' + 1) % 2 = 0 := by omega
        simp [hev, hev2, hpm1_sq]
  refine ⟨?_, ?_⟩
  · rw [(euler_criterion_and_gauss_lemma_init r (r - 1) hr hr_odd (by omega) (by omega)).1, hpm1_pow R]
    dsimp only [R]
    by_cases h4 : r % 4 = 1
    · have : ((r - 1) / 2) % 2 = 0 := by omega
      simp [this, h4]
    · have : ((r - 1) / 2) % 2 ≠ 0 := by omega
      simp [this, h4]; omega
  · intro a b ha0 har hb0 hbr hna hnb
    have hab0 : 0 < (a * b) % r := by
      by_cases h0 : (a * b) % r = 0
      · rcases prime_dvd_mul hr (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
        · have := Nat.le_of_dvd ha0 h1; omega
        · have := Nat.le_of_dvd hb0 h2; omega
      · omega
    have habr : (a * b) % r < r := Nat.mod_lt _ (by omega)
    rw [(euler_criterion_and_gauss_lemma_init r ((a * b) % r) hr hr_odd hab0 habr).1]
    have ha_pow := (euler_criterion_and_gauss_lemma_init r a hr hr_odd ha0 har).2.1.mp hna
    have hb_pow := (euler_criterion_and_gauss_lemma_init r b hr hr_odd hb0 hbr).2.1.mp hnb
    have hpow_mod : ∀ x m : Nat, ((x % r) ^ m) % r = (x ^ m) % r := by
      intro x m; induction m with
      | zero => simp
      | succ m' ih =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_mod (x ^ m'), Nat.mod_mod, ← Nat.mul_mod]
    have hmul_pow : ∀ x y m : Nat, (x * y) ^ m = (x ^ m) * (y ^ m) := by
      intro x y m; induction m with
      | zero => simp
      | succ m' ih => rw [Nat.pow_succ, ih]; simp only [Nat.pow_succ]; ac_rfl
    rw [hpow_mod (a * b) R, hmul_pow a b R, Nat.mul_mod, ha_pow, hb_pow, hpm1_sq]

/-- Eisenstein's Parity Lemma in Pure `Init`:
    For odd prime `p` (`p % 2 = 1`) and ANY odd integer `q` (`q % 2 = 1`) not divisible by `p`,
    `gaussMu p (q % p) % 2 = (sum1 ((p - 1) / 2) (fun x => (q * x) / p)) % 2`. -/
theorem eisenstein_parity_init (p q : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hq_odd : q % 2 = 1) (hp_ndvd_q : ¬ (p ∣ q)) :
    (gaussMu p (q % p)) % 2 = (sum1 ((p - 1) / 2) (fun x => (q * x) / p)) % 2 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let P := (p - 1) / 2
  let a := q % p
  have ha0 : 0 < a := by
    by_cases h0 : a = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hp_ndvd_q
    · omega
  have hap : a < p := Nat.mod_lt _ (by omega)
  rcases gaussRbar_bij p a hp hp_odd ha0 hap with ⟨hbnd, hinj⟩
  have hsum_rbar := sum1_eq_id_of_inj P (gaussRbar p a) hbnd hinj
  -- Pointwise mod-2 identity: `x % 2 = ((q * x) / p + gaussRbar p a x + gaussEps p a x) % 2`
  have hpt : ∀ x, 1 ≤ x → x ≤ P →
      x % 2 = (((q * x) / p) + gaussRbar p a x + gaussEps p a x) % 2 := by
    intro x _ _
    have hdiv := Nat.div_add_mod (q * x) p
    have hrmod : (a * x) % p = (q * x) % p := by
      dsimp only [a]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hqx_mod2 : (q * x) % 2 = x % 2 := by rw [Nat.mul_mod, hq_odd]; omega
    have hpq_mod2 : (p * ((q * x) / p)) % 2 = ((q * x) / p) % 2 := by rw [Nat.mul_mod, hp_odd]; omega
    unfold gaussRbar gaussEps
    rw [hrmod]
    have hrlt : (q * x) % p < p := Nat.mod_lt _ (by omega)
    by_cases hgt : (p - 1) / 2 < (q * x) % p
    · simp only [hgt, ↓reduceIte]
      omega
    · simp only [hgt, ↓reduceIte]
      omega
  have hsum_mod2 : ∀ k ≤ P,
      (sum1 k (fun i => i)) % 2 =
      (sum1 k (fun x => (q * x) / p) + sum1 k (gaussRbar p a) + sum1 k (gaussEps p a)) % 2 := by
    intro k hkP
    induction k with
    | zero => simp [sum1]
    | succ k' ih =>
      have hprev := ih (by omega)
      have hk_pt := hpt (k' + 1) (by omega) hkP
      simp only [sum1]
      omega
  have hP := hsum_mod2 P (Nat.le_refl P)
  rw [hsum_rbar] at hP
  unfold gaussMu
  dsimp only [P, a] at hP ⊢
  omega

/-- Lattice-Rectangle Quotient Identity for distinct odd primes `p != q`:
    `sum1 ((p-1)/2) (fun x => (q*x)/p) + sum1 ((q-1)/2) (fun y => (p*y)/q) = ((p-1)/2) * ((q-1)/2)`. -/
theorem lattice_quotient_sum_init (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hne : p ≠ q) :
    sum1 ((p - 1) / 2) (fun x => (q * x) / p) + sum1 ((q - 1) / 2) (fun y => (p * y) / q) =
      ((p - 1) / 2) * ((q - 1) / 2) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  let P := (p - 1) / 2
  let Q := (q - 1) / 2
  -- No lattice points on diagonal `p * y = q * x` for `1 <= x <= P`, `1 <= y <= Q`:
  have hno_diag : ∀ x y, 1 ≤ x → x ≤ P → 1 ≤ y → y ≤ Q → p * y ≠ q * x := by
    intro x y hx1 hxP _ _ heq
    have hdvd : p ∣ q * x := ⟨y, heq.symm⟩
    rcases prime_dvd_mul hp hdvd with hpq | hpx
    · rcases hq.2 p hpq with h1 | hpeq
      · omega
      · exact hne hpeq
    · have := Nat.le_of_dvd hx1 hpx; omega
  -- `sum1 M (fun y => if y <= k then 1 else 0) = k` for `k <= M`:
  have hcnt_le : ∀ M k : Nat, k ≤ M → sum1 M (fun y => if y ≤ k then 1 else 0) = k := by
    intro M; induction M with
    | zero => intro k hk; have hk0 : k = 0 := (by omega); rw [hk0]; rfl
    | succ M' ih =>
      intro k hk; simp only [sum1]
      by_cases htop : k = M' + 1
      · subst htop
        have hcg : sum1 M' (fun y => if y ≤ M' + 1 then 1 else 0) =
            sum1 M' (fun y => if y ≤ M' then 1 else 0) :=
          sum1_congr M' _ _ (fun y _ hy => by have h1 : y ≤ M' + 1 := (by omega); simp [hy, h1])
        rw [hcg, ih M' (Nat.le_refl _)]; simp
      · have hkM' : k ≤ M' := by omega
        have hnle : ¬ (M' + 1 ≤ k) := by omega
        simp only [hnle, ↓reduceIte, Nat.add_zero]
        exact ih k hkM'
  -- For `1 <= x <= P`, `(q * x) / p = sum1 Q (fun y => if p * y < q * x then 1 else 0)`:
  have hrow : ∀ x, 1 ≤ x → x ≤ P →
      (q * x) / p = sum1 Q (fun y => if p * y < q * x then 1 else 0) := by
    intro x hx1 hxP
    have hq_le_Q : (q * x) / p ≤ Q := by
      have h2x : 2 * x ≤ p - 1 := by dsimp only [P] at hxP; omega
      have hlt : q * (2 * x) < p * (q + 1) := by
        have h1 : q * (2 * x) ≤ q * (p - 1) := Nat.mul_le_mul_left q h2x
        have h2 : q * (p - 1) + q = q * p := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : q ≤ q * p := by have := Nat.mul_le_mul_left q (by omega : 1 ≤ p); omega
          omega
        have h3 : p * (q + 1) = q * p + p := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p q]
        omega
      have h2Q1 : 2 * (Q + 1) = q + 1 := by dsimp only [Q]; omega
      by_cases hge : Q + 1 ≤ (q * x) / p
      · exfalso
        have hmul := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p hge)
        have h2pQ : 2 * (p * (Q + 1)) = p * (q + 1) := by
          calc 2 * (p * (Q + 1)) = p * (2 * (Q + 1)) := by ac_rfl
            _ = p * (q + 1) := by rw [h2Q1]
        have hle_div : p * ((q * x) / p) ≤ q * x := by
          have := Nat.div_add_mod (q * x) p; omega
        have h2qx : 2 * (p * ((q * x) / p)) ≤ q * (2 * x) := by
          have := Nat.mul_le_mul_left 2 hle_div
          have ha : 2 * (q * x) = q * (2 * x) := by ac_rfl
          omega
        omega
      · omega
    have hcg : sum1 Q (fun y => if p * y < q * x then 1 else 0) =
        sum1 Q (fun y => if y ≤ (q * x) / p then 1 else 0) := by
      apply sum1_congr; intro y hy1 hyQ
      have hne_xy := hno_diag x y hx1 hxP hy1 hyQ
      have hdiv := Nat.div_add_mod (q * x) p
      have hrem_lt : (q * x) % p < p := Nat.mod_lt _ (by omega)
      by_cases hyle : y ≤ (q * x) / p
      · have hpy_le : p * y ≤ p * ((q * x) / p) := Nat.mul_le_mul_left p hyle
        have hpy_lt : p * y < q * x := by omega
        simp [hyle, hpy_lt]
      · have hgt : (q * x) / p + 1 ≤ y := by omega
        have hpy_ge : p * ((q * x) / p + 1) ≤ p * y := Nat.mul_le_mul_left p hgt
        rw [Nat.mul_add, Nat.mul_one] at hpy_ge
        have hnlt : ¬ (p * y < q * x) := by omega
        simp [hyle, hnlt]
    rw [hcg, hcnt_le Q ((q * x) / p) hq_le_Q]
  -- Symmetrically for `1 <= y <= Q`:
  have hcol : ∀ y, 1 ≤ y → y ≤ Q →
      (p * y) / q = sum1 P (fun x => if q * x < p * y then 1 else 0) := by
    intro y hy1 hyQ
    have hp_le_P : (p * y) / q ≤ P := by
      have h2y : 2 * y ≤ q - 1 := by dsimp only [Q] at hyQ; omega
      have hlt : p * (2 * y) < q * (p + 1) := by
        have h1 : p * (2 * y) ≤ p * (q - 1) := Nat.mul_le_mul_left p h2y
        have h2 : p * (q - 1) + p = p * q := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : p ≤ p * q := by have := Nat.mul_le_mul_left p (by omega : 1 ≤ q); omega
          omega
        have h3 : q * (p + 1) = p * q + q := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q p]
        omega
      have h2P1 : 2 * (P + 1) = p + 1 := by dsimp only [P]; omega
      by_cases hge : P + 1 ≤ (p * y) / q
      · exfalso
        have hmul := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left q hge)
        have h2qP : 2 * (q * (P + 1)) = q * (p + 1) := by
          calc 2 * (q * (P + 1)) = q * (2 * (P + 1)) := by ac_rfl
            _ = q * (p + 1) := by rw [h2P1]
        have hle_div : q * ((p * y) / q) ≤ p * y := by
          have := Nat.div_add_mod (p * y) q; omega
        have h2py : 2 * (q * ((p * y) / q)) ≤ p * (2 * y) := by
          have := Nat.mul_le_mul_left 2 hle_div
          have ha : 2 * (p * y) = p * (2 * y) := by ac_rfl
          omega
        omega
      · omega
    have hcg : sum1 P (fun x => if q * x < p * y then 1 else 0) =
        sum1 P (fun x => if x ≤ (p * y) / q then 1 else 0) := by
      apply sum1_congr; intro x hx1 hxP
      have hne_xy := hno_diag x y hx1 hxP hy1 hyQ
      have hdiv := Nat.div_add_mod (p * y) q
      have hrem_lt : (p * y) % q < q := Nat.mod_lt _ (by omega)
      by_cases hxle : x ≤ (p * y) / q
      · have hqx_le : q * x ≤ q * ((p * y) / q) := Nat.mul_le_mul_left q hxle
        have hqx_lt : q * x < p * y := by omega
        simp [hxle, hqx_lt]
      · have hgt : (p * y) / q + 1 ≤ x := by omega
        have hqx_ge : q * ((p * y) / q + 1) ≤ q * x := Nat.mul_le_mul_left q hgt
        rw [Nat.mul_add, Nat.mul_one] at hqx_ge
        have hnlt : ¬ (q * x < p * y) := by omega
        simp [hxle, hnlt]
    rw [hcg, hcnt_le P ((p * y) / q) hp_le_P]
  -- Fubini swap + partition of `P * Q` off-diagonal cells:
  have hsum_add : ∀ A (f g : Nat → Nat), sum1 A (fun i => f i + g i) = sum1 A f + sum1 A g := by
    intro A f g; induction A with
    | zero => rfl
    | succ A' ih => simp only [sum1, ih]; omega
  have hfubini : ∀ A B (F : Nat → Nat → Nat),
      sum1 A (fun x => sum1 B (fun y => F x y)) = sum1 B (fun y => sum1 A (fun x => F x y)) := by
    intro A B F; induction A with
    | zero =>
      have : sum1 B (fun _ => 0) = 0 := by induction B with | zero => rfl | succ B' ih => simp [sum1, ih]
      simp [sum1, this]
    | succ A' ih =>
      simp only [sum1]
      rw [ih, ← hsum_add]
  have hL : sum1 P (fun x => (q * x) / p) =
      sum1 P (fun x => sum1 Q (fun y => if p * y < q * x then 1 else 0)) :=
    sum1_congr P _ _ hrow
  have hR : sum1 Q (fun y => (p * y) / q) =
      sum1 P (fun x => sum1 Q (fun y => if q * x < p * y then 1 else 0)) := by
    rw [hfubini]
    exact sum1_congr Q _ _ hcol
  have haddP :
      sum1 P (fun x => sum1 Q (fun y => if p * y < q * x then 1 else 0)) +
      sum1 P (fun x => sum1 Q (fun y => if q * x < p * y then 1 else 0)) =
      sum1 P (fun x => sum1 Q (fun y => (if p * y < q * x then 1 else 0) + (if q * x < p * y then 1 else 0))) := by
    rw [← hsum_add]
    exact sum1_congr P _ _ (fun x _ _ => (hsum_add Q _ _).symm)
  rw [hL, hR, haddP]
  have hinner : ∀ x, 1 ≤ x → x ≤ P →
      sum1 Q (fun y => (if p * y < q * x then 1 else 0) + (if q * x < p * y then 1 else 0)) = Q := by
    intro x hx1 hxP
    have hcg : sum1 Q (fun y => (if p * y < q * x then 1 else 0) + (if q * x < p * y then 1 else 0)) =
        sum1 Q (fun _ => 1) := by
      apply sum1_congr; intro y hy1 hyQ
      have hne_xy := hno_diag x y hx1 hxP hy1 hyQ
      by_cases hlt : p * y < q * x
      · have hgt : ¬ (q * x < p * y) := by omega
        simp [hlt, hgt]
      · have hgt : q * x < p * y := by omega
        simp [hlt, hgt]
    have hones : ∀ M, sum1 M (fun _ => 1) = M := by
      intro M; induction M with | zero => rfl | succ M' ih => simp [sum1, ih]
    rw [hcg, hones]
  have houter : sum1 P (fun x => sum1 Q (fun y => (if p * y < q * x then 1 else 0) + (if q * x < p * y then 1 else 0))) =
      sum1 P (fun _ => Q) := sum1_congr P _ _ hinner
  have hconst : ∀ M c0, sum1 M (fun _ => c0) = M * c0 := by
    intro M c0; induction M with
    | zero => simp [sum1]
    | succ M' ih => simp [sum1, ih, Nat.add_mul]
  rw [houter, hconst]

/-- Theorem 14: Gauss's Full Quadratic Reciprocity Law in Pure `Init` (ZERO Mathlib!) —
    For any two distinct odd primes `p != q`:
      `IsQR p q ↔ (if p % 4 = 3 ∧ q % 4 = 3 then ¬ IsQR q p else IsQR q p)`.
    In particular, whenever `p % 4 = 1`, `IsQR p q ↔ IsQR q p`! -/
theorem quadratic_reciprocity_init (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hne : p ≠ q) :
    (IsQR p q ↔ (if p % 4 = 3 ∧ q % 4 = 3 then ¬ IsQR q p else IsQR q p)) ∧
    (p % 4 = 1 → (IsQR p q ↔ IsQR q p)) := by
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
    · omega
  have hq_odd : q % 2 = 1 := by
    by_cases h2 : q % 2 = 0
    · rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
    · omega
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hd; rcases hq.2 p hd with h1 | hpeq <;> omega
  have hq_ndvd_p : ¬ (q ∣ p) := by
    intro hd; rcases hp.2 q hd with h1 | hqeq <;> omega
  have hqp0 : 0 < q % p := by
    by_cases h0 : q % p = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hp_ndvd_q
    · omega
  have hpq0 : 0 < p % q := by
    by_cases h0 : p % q = 0
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hq_ndvd_p
    · omega
  have hqr_mod_p : IsQR p q ↔ IsQR p (q % p) := by
    unfold IsQR; simp
  have hqr_mod_q : IsQR q p ↔ IsQR q (p % q) := by
    unfold IsQR; simp
  have hg_p := (euler_criterion_and_gauss_lemma_init p (q % p) hp hp_odd hqp0 (Nat.mod_lt _ (by omega))).2.2
  have hg_q := (euler_criterion_and_gauss_lemma_init q (p % q) hq hq_odd hpq0 (Nat.mod_lt _ (by omega))).2.2
  have he_p := eisenstein_parity_init p q hp hp_odd hq_odd hp_ndvd_q
  have he_q := eisenstein_parity_init q p hq hq_odd hp_odd hq_ndvd_p
  have hlat := lattice_quotient_sum_init p q hp hq hp_odd hq_odd hne
  have hmain : IsQR p q ↔ (if p % 4 = 3 ∧ q % 4 = 3 then ¬ IsQR q p else IsQR q p) := by
    rw [hqr_mod_p, hqr_mod_q, hg_p, hg_q]
    by_cases hboth3 : p % 4 = 3 ∧ q % 4 = 3
    · simp only [hboth3, and_self, ↓reduceIte]
      have hPQ_odd : (((p - 1) / 2) * ((q - 1) / 2)) % 2 = 1 := by
        rw [Nat.mul_mod]
        have hP1 : ((p - 1) / 2) % 2 = 1 := by omega
        have hQ1 : ((q - 1) / 2) % 2 = 1 := by omega
        rw [hP1, hQ1]
      omega
    · simp only [hboth3, ↓reduceIte]
      have hPQ_even : (((p - 1) / 2) * ((q - 1) / 2)) % 2 = 0 := by
        rw [Nat.mul_mod]
        have : ((p - 1) / 2) % 2 = 0 ∨ ((q - 1) / 2) % 2 = 0 := by omega
        rcases this with h0 | h0 <;> rw [h0] <;> simp
      omega
  refine ⟨hmain, ?_⟩
  intro hp4
  have hnb : ¬ (p % 4 = 3 ∧ q % 4 = 3) := by omega
  rw [hmain]; simp [hnb]

/-- Helper for Reciprocity Sign Law: for prime `p ≡ 1 (mod 4)` and ANY odd `M >= 1` coprime to `p`
    such that `(p + s^2) % M = 0` for some `s` coprime to `M`,
    `((M % p) ^ ((p - 1) / 2)) % p = if M % 4 = 1 then 1 else p - 1`
    (proved by prime-factor induction on `M` without needing composite Jacobi symbol boilerplate!). -/
theorem pow_half_of_div_p_plus_sq_init (p s : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1) :
    ∀ M : Nat, M % 2 = 1 → M.Coprime p → M.Coprime s → (p + s * s) % M = 0 →
      (M ^ ((p - 1) / 2)) % p = if M % 4 = 1 then 1 else p - 1 := by
  have hp5 : 5 ≤ p := by have := hp.1; omega
  have hp_odd : p % 2 = 1 := by omega
  let P := (p - 1) / 2
  have hmul_pow : ∀ x y m : Nat, (x * y) ^ m = (x ^ m) * (y ^ m) := by
    intro x y m; induction m with
    | zero => simp
    | succ m' ih => rw [Nat.pow_succ, ih]; simp only [Nat.pow_succ]; ac_rfl
  have hpow_mod : ∀ x m : Nat, ((x % p) ^ m) % p = (x ^ m) % p := by
    intro x m; induction m with
    | zero => simp
    | succ m' ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_mod (x ^ m'), Nat.mod_mod, ← Nat.mul_mod]
  have hpm1_sq := pred_sq_mod_one p (by omega)
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM_odd hMp hMs hdivM
    by_cases hM1 : M ≤ 1
    · have : M = 1 := by omega
      subst this; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
    · rcases exists_prime_factor_of_ge_two M (by omega) with ⟨r, hrp, K, hMK⟩
      have hr_odd : r % 2 = 1 := by
        by_cases hr2 : r % 2 = 0
        · have : M % 2 = 0 := by rw [hMK, Nat.mul_mod, hr2]; simp
          omega
        · omega
      have hr3 : 3 ≤ r := by have := hrp.1; omega
      have hK_pos : 0 < K := by
        cases K with | zero => rw [Nat.mul_zero] at hMK; omega | succ k => exact Nat.zero_lt_succ k
      have hK_odd : K % 2 = 1 := by
        by_cases hK2 : K % 2 = 0
        · have : M % 2 = 0 := by rw [hMK, Nat.mul_mod, hK2]; simp
          omega
        · omega
      have hK_lt : K < M := by
        have : K * 1 < K * r := Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) hK_pos
        rw [Nat.mul_comm r K] at hMK; omega
      have hr_p_ne : p ≠ r := by
        intro heq; subst heq
        have : p ∣ Nat.gcd M p := Nat.dvd_gcd ⟨K, hMK⟩ (Nat.dvd_refl p)
        rw [hMp] at this; have := Nat.le_of_dvd (by decide) this; omega
      have hKp : K.Coprime p := by
        rcases hp.2 (Nat.gcd K p) (Nat.gcd_dvd_right K p) with h1 | hpeq
        · exact h1
        · exfalso
          have h1 : p ∣ M := by
            rw [hMK]; exact Nat.dvd_trans (by rw [← hpeq]; exact Nat.gcd_dvd_left K p) ⟨r, Nat.mul_comm _ _⟩
          have h2 : p ∣ Nat.gcd M p := Nat.dvd_gcd h1 (Nat.dvd_refl p)
          rw [hMp] at h2; have := Nat.le_of_dvd (by decide) h2; omega
      have hKs : K.Coprime s := by
        have hd1 : Nat.gcd K s ∣ M := by rw [hMK]; exact Nat.dvd_trans (Nat.gcd_dvd_left K s) ⟨r, Nat.mul_comm _ _⟩
        have hd2 : Nat.gcd K s ∣ Nat.gcd M s := Nat.dvd_gcd hd1 (Nat.gcd_dvd_right K s)
        rw [hMs] at hd2; exact Nat.eq_one_of_dvd_one hd2
      have hrs : r.Coprime s := by
        have hd1 : Nat.gcd r s ∣ M := by rw [hMK]; exact Nat.dvd_trans (Nat.gcd_dvd_left r s) ⟨K, rfl⟩
        have hd2 : Nat.gcd r s ∣ Nat.gcd M s := Nat.dvd_gcd hd1 (Nat.gcd_dvd_right r s)
        rw [hMs] at hd2; exact Nat.eq_one_of_dvd_one hd2
      rcases Nat.dvd_of_mod_eq_zero hdivM with ⟨qM, hqM⟩
      have hdivK : (p + s * s) % K = 0 := by
        have : p + s * s = K * (r * qM) := by rw [hqM, hMK]; ac_rfl
        rw [this, Nat.mul_mod_right]
      have hdivR : (p + s * s) % r = 0 := by
        have : p + s * s = r * (K * qM) := by rw [hqM, hMK]; ac_rfl
        rw [this, Nat.mul_mod_right]
      have hrecK := ih K hK_lt hK_odd hKp hKs hdivK
      -- Evaluate `(r ^ P) % p` via `quadratic_reciprocity_init`!
      have hsr0 : 0 < s % r := by
        by_cases h0 : s % r = 0
        · have : r ∣ Nat.gcd r s := Nat.dvd_gcd (Nat.dvd_refl r) (Nat.dvd_of_mod_eq_zero h0)
          rw [hrs] at this; have := Nat.le_of_dvd (by decide) this; omega
        · omega
      -- `IsQR r p <-> IsQR r (r - 1)`:
      -- since `p + s^2 ≡ 0 (mod r)`, `p * (inv s)^2 ≡ r - 1 (mod r)` and `p ≡ (r - 1) * s^2 (mod r)`!
      have hpr_iff_rm1 : IsQR r p ↔ IsQR r (r - 1) := by
        have hp_mod_r : p % r = ((r - 1) * ((s % r) * (s % r))) % r := by
          rcases Nat.dvd_of_mod_eq_zero hdivR with ⟨qr, hqr⟩
          -- `p + s^2 = r * qr`, and `(r - 1) * s^2 + s^2 = r * s^2`, so `(p + s^2) % r = 0 = (((r-1)*s^2) + s^2) % r`!
          have h1 : (p + s * s) % r = (((r - 1) * (s * s)) + s * s) % r := by
            rw [hdivR]
            have : (r - 1) * (s * s) + s * s = ((r - 1) + 1) * (s * s) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hr1 : (r - 1) + 1 = r := by omega
            rw [this, hr1, Nat.mul_mod_right]
          -- Add `(r - (s * s) % r)` to cancel `s * s` mod `r`:
          let rem := (s * s) % r
          have hrem_lt : rem < r := Nat.mod_lt _ (by omega)
          have hcancel_add : ∀ A : Nat, ((A + s * s) + (r - rem)) % r = A % r := by
            intro A
            have hd := Nat.div_add_mod (s * s) r
            have hss : s * s + (r - rem) = r * (s * s / r + 1) := by
              dsimp only [rem] at hrem_lt ⊢
              rw [Nat.mul_add, Nat.mul_one]; omega
            have hassoc : (A + s * s) + (r - rem) = A + (s * s + (r - rem)) := by omega
            rw [hassoc, hss, Nat.add_mul_mod_self_left]
          have h2 : (((p + s * s) % r) + (r - rem)) % r = (((((r - 1) * (s * s)) + s * s) % r) + (r - rem)) % r := by
            rw [h1]
          rw [Nat.mod_add_mod, Nat.mod_add_mod, hcancel_add p, hcancel_add ((r - 1) * (s * s))] at h2
          rw [h2, Nat.mul_mod (r - 1) (s * s), Nat.mul_mod s s, ← Nat.mul_mod (r - 1)]
        constructor
        · intro hqr_p
          rcases modInv_spec r (s % r) hrp hsr0 (Nat.mod_lt _ (by omega)) with ⟨_, _, hsinv⟩
          have hprod := isQR_mul r p (modInv r (s % r) * modInv r (s % r)) hrp hqr_p
            ⟨modInv r (s % r), (modInv_spec r (s % r) hrp hsr0 (Nat.mod_lt _ (by omega))).2.1, rfl⟩
          rcases hprod with ⟨u, hur, husq⟩
          refine ⟨u, hur, ?_⟩
          rw [husq, Nat.mul_mod p, hp_mod_r, ← Nat.mul_mod]
          have hm : ((r - 1) * ((s % r) * (s % r))) * (modInv r (s % r) * modInv r (s % r)) =
              (r - 1) * (((s % r) * modInv r (s % r)) * ((s % r) * modInv r (s % r))) := by ac_rfl
          rw [hm, Nat.mul_mod (r - 1), Nat.mul_mod ((s % r) * _), hsinv, Nat.one_mul,
              Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mul_one, Nat.mod_mod]
        · intro hqr_m1
          have hprod := isQR_mul r (r - 1) ((s % r) * (s % r)) hrp hqr_m1 ⟨s % r, Nat.mod_lt _ (by omega), rfl⟩
          rcases hprod with ⟨u, hur, husq⟩
          exact ⟨u, hur, by rw [husq, ← hp_mod_r]⟩
      have hqr_pr : IsQR p r ↔ r % 4 = 1 := by
        rw [(quadratic_reciprocity_init p r hp hrp (by omega) hr3 hr_p_ne).2 hp4,
            hpr_iff_rm1, (first_supplementary_and_nonqr_mul_init r hrp hr3).1]
      have hrp0 : 0 < r % p := by
        by_cases h0 : r % p = 0
        · rcases hrp.2 p (Nat.dvd_of_mod_eq_zero h0) with h1 | hpeq <;> omega
        · omega
      have hr_pow : (r ^ P) % p = if r % 4 = 1 then 1 else p - 1 := by
        rw [← hpow_mod r P]
        have heul := euler_criterion_and_gauss_lemma_init p (r % p) hp hp_odd hrp0 (Nat.mod_lt _ (by omega))
        have hqr_mod : IsQR p (r % p) ↔ IsQR p r := by unfold IsQR; simp
        by_cases hr4 : r % 4 = 1
        · simp only [hr4, ↓reduceIte]
          exact heul.1.mp (hqr_mod.mpr (hqr_pr.mpr hr4))
        · simp only [hr4, ↓reduceIte]
          exact heul.2.1.mp (fun h => hr4 (hqr_pr.mp (hqr_mod.mp h)))
      -- Multiply `(r * K)^P % p = ((r^P % p) * (K^P % p)) % p`:
      rw [hMK, hmul_pow r K P, Nat.mul_mod, hr_pow, hrecK]
      have hr4_cases : r % 4 = 1 ∨ r % 4 = 3 := by omega
      have hK4_cases : K % 4 = 1 ∨ K % 4 = 3 := by omega
      rcases hr4_cases with hr4 | hr4 <;> rcases hK4_cases with hK4 | hK4
      · have hM4 : (r * K) % 4 = 1 := by rw [Nat.mul_mod, hr4, hK4]
        simp [hr4, hK4, hM4, Nat.mod_eq_of_lt (by omega : 1 < p)]
      · have hM4 : (r * K) % 4 = 3 := by rw [Nat.mul_mod, hr4, hK4]
        simp [hr4, hK4, hM4, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      · have hM4 : (r * K) % 4 = 3 := by rw [Nat.mul_mod, hr4, hK4]
        simp [hr4, hK4, hM4, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
      · have hM4 : (r * K) % 4 = 1 := by rw [Nat.mul_mod, hr4, hK4]
        simp [hr4, hK4, hM4, hpm1_sq]

/-- Theorem 15: Reciprocity Sign Law & Automatic `G_p`-Vertex Theorem in Pure `Init` —
    Whenever `p ≡ 1 (mod 8)` is prime, `0 < m`, `m ∣ J`, `2 * m < p`, and `(4 * J - 1) * q = p + 4 * m^2`
    for an odd prime `q < p` (which automatically has `q % 4 = 3`), `q` is AUTOMATICALLY a non-residue
    vertex `IsGpVertex p q` (without assuming `¬ IsQR p q`!) and succeeds at `t = 1` by Type II! -/
theorem dual_J_square_auto_gp_vertex (p J m q : Nat)
    (hp : IsPrime p) (hp8 : p % 8 = 1) (hq : IsPrime q) (hq_lt : q < p)
    (hm : 0 < m) (hmJ : m ∣ J) (h2m : 2 * m < p)
    (heq : (4 * J - 1) * q = p + 4 * m * m) :
    IsGpVertex p q ∧ GpSourceSuccessTypeII p q 1 := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  have hp4 : p % 4 = 1 := by omega
  have hJ0 : 0 < J := by
    cases J with
    | zero => simp at heq; omega
    | succ j => exact Nat.zero_lt_succ j
  have h4mm_mod4 : (4 * m * m) % 4 = 0 := by
    rw [Nat.mul_assoc, Nat.mul_mod_right]
  have hq3 : 3 ≤ q := by
    have := hq.1
    by_cases hq2 : q = 2
    · subst hq2
      have hmod2 : ((4 * J - 1) * 2) % 2 = (p + 4 * m * m) % 2 := by rw [heq]
      omega
    · omega
  let M := 4 * J - 1
  have hM_mod4 : M % 4 = 3 := by dsimp only [M]; omega
  have hM_odd : M % 2 = 1 := by omega
  have hM_2m : M.Coprime (2 * m) := by
    have hM_2 : M.Coprime 2 := by
      have hd : Nat.gcd M 2 ∣ 2 := Nat.gcd_dvd_right M 2
      by_cases hg1 : Nat.gcd M 2 = 1
      · exact hg1
      · have hg2 : Nat.gcd M 2 = 2 := by
          have := Nat.le_of_dvd (by decide) hd
          have := Nat.gcd_pos_of_pos_right M (by decide : 0 < 2); omega
        have : 2 ∣ M := by rw [← hg2]; exact Nat.gcd_dvd_left M 2
        rcases this with ⟨k, hk⟩; omega
    have hM_m : M.Coprime m := by
      rcases hmJ with ⟨k, hk⟩
      let g := Nat.gcd M m
      have hgM : g ∣ M := Nat.gcd_dvd_left M m
      have hgm : g ∣ m := Nat.gcd_dvd_right M m
      have hg4J : g ∣ 4 * J := by
        rw [hk]; refine Nat.dvd_trans hgm ⟨4 * k, by ac_rfl⟩
      rcases hgM with ⟨a1, ha1⟩; rcases hg4J with ⟨a2, ha2⟩
      have hg1 : g ∣ 1 := by
        refine ⟨a2 - a1, ?_⟩
        have hle : a1 ≤ a2 := by
          by_cases hgt : a2 < a1
          · have hmul := Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_right M hm)
            change g * a2 < g * a1 at hmul
            rw [← ha2, ← ha1] at hmul
            dsimp only [M] at hmul; omega
          · omega
        rw [Nat.mul_sub_left_distrib, ← ha2, ← ha1]; dsimp only [M]; omega
      exact Nat.eq_one_of_dvd_one hg1
    exact Nat.Coprime.mul_right hM_2 hM_m
  have hMp : M.Coprime p := by
    rcases hp.2 (Nat.gcd M p) (Nat.gcd_dvd_right M p) with h1 | hpeq
    · exact h1
    · exfalso
      have hpM : p ∣ M := by rw [← hpeq]; exact Nat.gcd_dvd_left M p
      rcases hpM with ⟨k, hk⟩
      have hp4m2 : p ∣ (2 * m) * (2 * m) := by
        refine ⟨k * q - 1, ?_⟩
        have hk0 : 0 < k := by cases k with | zero => simp at hk; dsimp only [M] at hk; omega | succ n => exact Nat.zero_lt_succ n
        have h1le : 1 ≤ k * q := Nat.mul_pos hk0 (by omega)
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hpkq : p * (k * q) = M * q := by rw [hk]; ac_rfl
        have h4m : (2 * m) * (2 * m) = 4 * m * m := by ac_rfl
        rw [hpkq, h4m]; dsimp only [M] at heq ⊢; omega
      rcases prime_dvd_mul hp hp4m2 with hd | hd <;>
        (have := Nat.le_of_dvd (by omega : 0 < 2 * m) hd; omega)
  have hdivM : (p + (2 * m) * (2 * m)) % M = 0 := by
    have h4m : p + (2 * m) * (2 * m) = M * q := by
      have : (2 * m) * (2 * m) = 4 * m * m := by ac_rfl
      rw [this]; dsimp only [M]; exact heq.symm
    rw [h4m, Nat.mul_mod_right]
  have hM_pow := pow_half_of_div_p_plus_sq_init p (2 * m) hp hp4 M hM_odd hMp hM_2m hdivM
  have hM_n1 : M % 4 ≠ 1 := by omega
  simp only [hM_n1, ↓reduceIte] at hM_pow
  have hq_nqr : ¬ IsQR p q := by
    intro hqr_q
    let P := (p - 1) / 2
    have hq_pow := (euler_criterion_and_gauss_lemma_init p q hp (by omega) (by omega) hq_lt).1.mp hqr_q
    have hmul_pow : (M * q) ^ P = (M ^ P) * (q ^ P) := by
      induction P with | zero => simp | succ n ih => rw [Nat.pow_succ, ih]; simp only [Nat.pow_succ]; ac_rfl
    have hMq_pm1 : ((M * q) ^ P) % p = p - 1 := by
      rw [hmul_pow, Nat.mul_mod, hM_pow, hq_pow, Nat.mul_one, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    have h2m_qr : IsQR p ((2 * m * (2 * m)) % p) := ⟨2 * m, h2m, by simp⟩
    have h2m_pos : 0 < (2 * m * (2 * m)) % p := by
      by_cases h0 : (2 * m * (2 * m)) % p = 0
      · rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hd | hd <;>
          (have := Nat.le_of_dvd (by omega) hd; omega)
      · omega
    have h2m_pow1 := (euler_criterion_and_gauss_lemma_init p ((2 * m * (2 * m)) % p) hp (by omega) h2m_pos (Nat.mod_lt _ (by omega))).1.mp h2m_qr
    have hMq_mod : (M * q) % p = (2 * m * (2 * m)) % p := by
      have h4m : M * q = (2 * m * (2 * m)) + 1 * p := by
        have : 2 * m * (2 * m) = 4 * m * m := by ac_rfl
        rw [this, Nat.one_mul]; dsimp only [M]; omega
      rw [h4m, Nat.add_mul_mod_self_right]
    have hpow_mod : ∀ x k : Nat, ((x % p) ^ k) % p = (x ^ k) % p := by
      intro x k; induction k with
      | zero => simp
      | succ k' ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_mod (x ^ k'), Nat.mod_mod, ← Nat.mul_mod]
    rw [← hMq_mod, hpow_mod (M * q) P] at h2m_pow1
    dsimp only [P] at hMq_pm1 h2m_pow1
    omega
  have hqv : IsGpVertex p q := ⟨hq, hq3, hq_lt, hq_nqr⟩
  have hq4 : q % 4 = 3 := by
    have hmod4 : (M * q) % 4 = (p + 4 * m * m) % 4 := by dsimp only [M]; rw [heq]
    rw [Nat.mul_mod, hM_mod4, Nat.add_mod, hp4, h4mm_mod4] at hmod4
    have hq_odd : q % 2 = 1 := by
      by_cases h2 : q % 2 = 0
      · rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
      · omega
    omega
  have hsig1 : sigma4 q = 1 := by unfold sigma4; simp [hq4]
  refine ⟨hqv, m * m, Nat.mul_pos hm hm, ?_⟩
  have hc_eq : sigma4 q * q * 1 * 1 = q := by rw [hsig1]; omega
  rw [hc_eq]
  have hqp_ndvd : ¬ (p ∣ q) := by intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have h4pq : (p + q) % 4 = 0 := by omega
  apply (type2_odd_shift_iff_dual_J_d p q (m * m) hp (by omega) hqp_ndvd h4pq (Nat.mul_pos hm hm)).mpr
  refine ⟨J, hJ0, ?_, ?_⟩
  · rcases hmJ with ⟨k, hk⟩; exact ⟨k * k, by rw [hk]; ac_rfl⟩
  · have : 4 * (m * m) = 4 * m * m := by ac_rfl
    rw [this]; exact heq

/-! ### Section 4: Exact Local-Root Forced-Edge Equivalence, ParallaxSol's `r <= T_q + 2`, & 4 Exception Certificates -/

theorem sq_sub_self_mod (r s : Nat) (hs : s ≤ r) : ((r - s) * (r - s)) % r = (s * s) % r := by
  let u := r - s
  have hr_eq : r = u + s := by omega
  have hid : u * u + (s + s) * r = s * s + r * r := by
    rw [hr_eq]
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  have hl : (u * u + (s + s) * r) % r = (u * u) % r := Nat.add_mul_mod_self_right _ _ _
  have hr : (s * s + r * r) % r = (s * s) % r := Nat.add_mul_mod_self_right _ _ _
  dsimp only [u] at hl
  rw [← hl, hid, hr]

theorem sig_q_mul_t2_mod4 (p q t : Nat) (hp4 : p % 4 = 1) (hq_odd : q % 2 = 1) (ht_odd : t % 2 = 1) :
    (p + sigma4 q * q * t * t) % 4 = 0 := by
  have ht2 : (t * t) % 4 = 1 := by
    have : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.mul_mod, h]
  have hsq : (sigma4 q * q) % 4 = 3 := by
    by_cases hq4 : q % 4 = 3
    · have hs : sigma4 q = 1 := by unfold sigma4; simp [hq4]
      rw [hs, Nat.one_mul, hq4]
    · have hs : sigma4 q = 3 := by unfold sigma4; simp [hq4]
      have hq1 : q % 4 = 1 := by omega
      rw [hs, Nat.mul_mod, hq1]
  have hm : sigma4 q * q * t * t = (sigma4 q * q) * (t * t) := by ac_rfl
  rw [Nat.add_mod, hp4, hm, Nat.mul_mod, hsq, ht2]

/-- Theorem 16a: Exact Local-Root Forced-Edge Equivalence (`↔`) for Type-II-only Graph `G_p^II` —
    When `q` fails all Type II sources `< 3*p`, an odd prime `r < p` (`¬ IsQR p r`) is a `G_p^II`-child of `q`
    IF AND ONLY IF there is an odd `t0 < r` with `sigma4 q * q * t0^2 < 3*p` and `(p + sigma4 q * q * t0^2) % r = 0`. -/
theorem gp_edge_type2_iff_local_odd_root (p q r : Nat)
    (hp : IsPrime p) (hp4 : p % 4 = 1) (hq_odd : q % 2 = 1)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (hr_lt : r < p) (hr_nqr : ¬ IsQR p r)
    (hfail : ∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccessTypeII p q t) :
    IsGpEdgeTypeII p q r ↔
      ∃ t0 : Nat, t0 % 2 = 1 ∧ 0 < t0 ∧ t0 < r ∧
        sigma4 q * q * t0 * t0 < 3 * p ∧ (p + sigma4 q * q * t0 * t0) % r = 0 := by
  have hr_odd : r % 2 = 1 := by
    by_cases h2 : r % 2 = 0
    · rcases hr.2 2 ⟨r / 2, by omega⟩ with h | h <;> omega
    · omega
  constructor
  · rintro ⟨t1, ⟨ht1_odd, ht1_pos, hc1_lt⟩, _, _, _, hr_dvd_x⟩
    have h4 := sig_q_mul_t2_mod4 p q t1 hp4 hq_odd ht1_odd
    have hx4 : 4 * ((p + sigma4 q * q * t1 * t1) / 4) = p + sigma4 q * q * t1 * t1 := by omega
    have hr_dvd_sum : r ∣ p + sigma4 q * q * t1 * t1 := by
      rcases hr_dvd_x with ⟨kx, hkx⟩
      refine ⟨4 * kx, ?_⟩
      have : r * (4 * kx) = 4 * (r * kx) := by ac_rfl
      rw [this, ← hkx, hx4]
    let s := t1 % r
    have hs_lt : s < r := Nat.mod_lt _ (by omega)
    have hs_pos : 0 < s := by
      by_cases h0 : s = 0
      · have hrdt : r ∣ t1 := Nat.dvd_of_mod_eq_zero h0
        rcases hrdt with ⟨kt, hkt⟩
        rcases hr_dvd_sum with ⟨ks, hks⟩
        have hrdp : r ∣ p := by
          refine ⟨ks - sigma4 q * q * kt * t1, ?_⟩
          have hmul_r : r * (sigma4 q * q * kt * t1) = sigma4 q * q * t1 * t1 := by
            calc r * (sigma4 q * q * kt * t1) = sigma4 q * q * (r * kt) * t1 := by ac_rfl
              _ = sigma4 q * q * t1 * t1 := by rw [← hkt]
          have hle : sigma4 q * q * kt * t1 ≤ ks := by
            by_cases hgt : ks < sigma4 q * q * kt * t1
            · have := Nat.mul_lt_mul_of_pos_left hgt (by omega : 0 < r); omega
            · omega
          rw [Nat.mul_sub_left_distrib, hmul_r, ← hks]; omega
        rcases hp.2 r hrdp with h1 | hpeq <;> omega
      · omega
    let t0 := if s % 2 = 1 then s else r - s
    have ht0_odd : t0 % 2 = 1 := by dsimp only [t0]; split <;> omega
    have ht0_pos : 0 < t0 := by dsimp only [t0]; split <;> omega
    have ht0_lt : t0 < r := by dsimp only [t0]; split <;> omega
    have ht0_le_t1 : t0 ≤ t1 := by
      dsimp only [t0]
      split
      · exact Nat.mod_le t1 r
      · next hseven =>
        let k := t1 / r
        have hdiv_k : r * k + s = t1 := Nat.div_add_mod t1 r
        cases hk : k with
        | zero =>
          rw [hk, Nat.mul_zero, Nat.zero_add] at hdiv_k
          rw [hdiv_k] at hseven
          exact absurd ht1_odd hseven
        | succ k' =>
          have hr_le : r ≤ r * (k' + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_add_left r (r * k')
          rw [hk] at hdiv_k
          exact Nat.le_trans (Nat.sub_le r s) (Nat.le_trans hr_le (by rw [← hdiv_k]; exact Nat.le_add_right _ _))
    have hc0_lt : sigma4 q * q * t0 * t0 < 3 * p := by
      have h1 : sigma4 q * q * t0 ≤ sigma4 q * q * t1 := Nat.mul_le_mul_left _ ht0_le_t1
      have h2 : sigma4 q * q * t0 * t0 ≤ sigma4 q * q * t1 * t1 := Nat.mul_le_mul h1 ht0_le_t1
      omega
    have ht0_sq_mod : (t0 * t0) % r = (t1 * t1) % r := by
      have hs_sq : (t1 * t1) % r = (s * s) % r := by
        dsimp only [s]; rw [Nat.mul_mod t1 t1]
      rw [hs_sq]; dsimp only [t0]; split
      · rfl
      · exact sq_sub_self_mod r s (by omega)
    have hsum_mod0 : (p + sigma4 q * q * t0 * t0) % r = 0 := by
      have hm0 : sigma4 q * q * t0 * t0 = (sigma4 q * q) * (t0 * t0) := by ac_rfl
      have hm1 : sigma4 q * q * t1 * t1 = (sigma4 q * q) * (t1 * t1) := by ac_rfl
      rw [Nat.add_mod, hm0, Nat.mul_mod (sigma4 q * q), ht0_sq_mod, ← Nat.mul_mod, ← hm1, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hr_dvd_sum
    exact ⟨t0, ht0_odd, ht0_pos, ht0_lt, hc0_lt, hsum_mod0⟩
  · rintro ⟨t0, ht0_odd, ht0_pos, _, hc0_lt, hmod0⟩
    have hsrc : IsGpSource p q t0 := ⟨ht0_odd, ht0_pos, hc0_lt⟩
    have h4 := sig_q_mul_t2_mod4 p q t0 hp4 hq_odd ht0_odd
    have hx4 : 4 * ((p + sigma4 q * q * t0 * t0) / 4) = p + sigma4 q * q * t0 * t0 := by omega
    have hr4_cop : r.Coprime 4 := by
      rcases hr.2 (Nat.gcd r 4) (Nat.gcd_dvd_left r 4) with h1 | hreq
      · exact h1
      · exfalso
        have hr_dvd4 : r ∣ 2 * 2 := by rw [← hreq]; exact Nat.gcd_dvd_right r 4
        rcases prime_dvd_mul hr hr_dvd4 with h2 | h2 <;> (have := Nat.le_of_dvd (by decide) h2; omega)
    have hr_dvd_4x : r ∣ 4 * ((p + sigma4 q * q * t0 * t0) / 4) := by
      rw [hx4]; exact Nat.dvd_of_mod_eq_zero hmod0
    exact ⟨t0, hsrc, hfail t0 hsrc, hr, hr_nqr, Nat.Coprime.dvd_of_dvd_mul_left hr4_cop hr_dvd_4x⟩

/-- Theorem 16b: Exact Local-Root Forced-Edge Equivalence (`↔`) for Two-Branch Graph `G_p`. -/
theorem gp_edge_iff_local_odd_root (p q r : Nat)
    (hp : IsPrime p) (hp4 : p % 4 = 1) (hq_odd : q % 2 = 1)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (hr_lt : r < p) (hr_nqr : ¬ IsQR p r)
    (hfail : ∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccess p q t) :
    IsGpEdge p q r ↔
      ∃ t0 : Nat, t0 % 2 = 1 ∧ 0 < t0 ∧ t0 < r ∧
        sigma4 q * q * t0 * t0 < 3 * p ∧ (p + sigma4 q * q * t0 * t0) % r = 0 := by
  have hfail2 : ∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccessTypeII p q t :=
    fun t hsrc ⟨d, hd0, hdd, hm⟩ => hfail t hsrc ⟨d, hd0, hdd, Or.inl hm⟩
  rw [← gp_edge_type2_iff_local_odd_root p q r hp hp4 hq_odd hr hr3 hr_lt hr_nqr hfail2]
  constructor
  · rintro ⟨t, hsrc, _, hrp, hrn, hrd⟩; exact ⟨t, hsrc, hfail2 t hsrc, hrp, hrn, hrd⟩
  · rintro ⟨t, hsrc, _, hrp, hrn, hrd⟩; exact ⟨t, hsrc, hfail t hsrc, hrp, hrn, hrd⟩

/-- Theorem 17: First Lean Formalization of ParallaxSol's `>>14` Character-Only `r <= T_q + 2` Forced-Edge Theorem
    in 100% Pure `Init` (ZERO Mathlib!) —
    If `q` fails all Type II sources (resp. all two-branch sources), `r < p` is an odd non-residue prime with
    `0 < (sigma4 q * q) % r`, `¬ IsQR r (r - (sigma4 q * q) % r)` (`(-A_q / r) = -1`), and
    `sigma4 q * q * (r - 2)^2 < 3 * p` (`r <= T_q + 2`), then `IsGpEdgeTypeII p q r` (resp. `IsGpEdge p q r`). -/
theorem parallax_forced_edge_Tq_plus_2_init (p q r : Nat)
    (hp : IsPrime p) (hp4 : p % 4 = 1) (hq_odd : q % 2 = 1)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (hr_lt : r < p) (hr_nqr : ¬ IsQR p r)
    (hAq_pos : 0 < (sigma4 q * q) % r)
    (hchar : ¬ IsQR r (r - (sigma4 q * q) % r))
    (hbound : sigma4 q * q * (r - 2) * (r - 2) < 3 * p) :
    ((∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccessTypeII p q t) → IsGpEdgeTypeII p q r) ∧
    ((∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccess p q t) → IsGpEdge p q r) := by
  have hr_odd : r % 2 = 1 := by
    by_cases h2 : r % 2 = 0
    · rcases hr.2 2 ⟨r / 2, by omega⟩ with h | h <;> omega
    · omega
  have hpr_ne : p ≠ r := by omega
  have hnqr_rp : ¬ IsQR r p := fun h => hr_nqr ((quadratic_reciprocity_init p r hp hr (by omega) hr3 hpr_ne).2 hp4 |>.mpr h)
  have hnqr_pmod : ¬ IsQR r (p % r) := by
    intro ⟨u, hur, husq⟩; rw [Nat.mod_mod] at husq; exact hnqr_rp ⟨u, hur, husq⟩
  have hp_mod_pos : 0 < p % r := by
    by_cases h0 : p % r = 0
    · rcases hp.2 r (Nat.dvd_of_mod_eq_zero h0) with h1 | hpeq <;> omega
    · omega
  let A := (sigma4 q * q) % r
  have hA_lt : A < r := Nat.mod_lt _ (by omega)
  let negA := r - A
  have hnegA_pos : 0 < negA := by dsimp only [negA]; omega
  have hnegA_lt : negA < r := by dsimp only [negA]; omega
  rcases modInv_spec r negA hr hnegA_pos hnegA_lt with ⟨hinv0, hinv_lt, hnegA_inv⟩
  have hnqr_inv : ¬ IsQR r (modInv r negA) := by
    intro hqr_i
    have h1 := (isPosQRBool_iff_IsQR r (modInv r negA) hr hinv0 hinv_lt).mpr hqr_i
    have h2 := modInv_preserves_qr r (modInv r negA) hr hinv_lt h1
    rw [modInv_involutive r negA hr hnegA_pos hnegA_lt] at h2
    exact hchar ((isPosQRBool_iff_IsQR r negA hr hnegA_pos hnegA_lt).mp h2)
  have hprod_qr := (first_supplementary_and_nonqr_mul_init r hr hr3).2
    (p % r) (modInv r negA) hp_mod_pos (Nat.mod_lt _ (by omega)) hinv0 hinv_lt hnqr_pmod hnqr_inv
  rcases hprod_qr with ⟨s, hsr, hssq⟩
  rw [Nat.mod_mod] at hssq
  have hs0 : 0 < s := by
    by_cases h0 : s = 0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_mod] at hssq
      rcases prime_dvd_mul hr (Nat.dvd_of_mod_eq_zero hssq.symm) with h1 | h2
      · have := Nat.le_of_dvd hp_mod_pos h1
        have := Nat.mod_lt p (by omega : 0 < r); omega
      · have := Nat.le_of_dvd hinv0 h2; omega
    · omega
  -- `(negA * (s * s)) % r = p % r`, hence `(p + sigma4 q * q * s * s) % r = 0`!
  have hnegA_ss : (negA * (s * s)) % r = p % r := by
    rw [Nat.mul_mod, hssq, ← Nat.mul_mod]
    have hm : negA * ((p % r) * modInv r negA) = (p % r) * (negA * modInv r negA) := by ac_rfl
    rw [hm, Nat.mul_mod, hnegA_inv, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
  let t0 := if s % 2 = 1 then s else r - s
  have ht0_odd : t0 % 2 = 1 := by dsimp only [t0]; split <;> omega
  have ht0_pos : 0 < t0 := by dsimp only [t0]; split <;> omega
  have ht0_lt : t0 < r := by dsimp only [t0]; split <;> omega
  have ht0_le_rm2 : t0 ≤ r - 2 := by omega
  have ht0_sq_mod : (t0 * t0) % r = (s * s) % r := by
    dsimp only [t0]; split
    · rfl
    · exact sq_sub_self_mod r s (by omega)
  have hsum0 : (p + sigma4 q * q * t0 * t0) % r = 0 := by
    have hm : sigma4 q * q * t0 * t0 = (sigma4 q * q) * (t0 * t0) := by ac_rfl
    rw [Nat.add_mod, hm, Nat.mul_mod (sigma4 q * q), ht0_sq_mod]
    change (p % r + (A * ((s * s) % r)) % r) % r = 0
    have hAss : (A * ((s * s) % r)) % r = (A * (s * s)) % r := by
      rw [Nat.mul_mod A (s * s) r, Nat.mod_eq_of_lt hA_lt]
    rw [hAss, ← hnegA_ss, ← Nat.add_mod]
    have hadd : negA * (s * s) + A * (s * s) = r * (s * s) := by
      rw [← Nat.add_mul]
      have : negA + A = r := by dsimp only [negA]; omega
      rw [this]
    rw [hadd, Nat.mul_mod_right]
  have hc0_lt : sigma4 q * q * t0 * t0 < 3 * p := by
    have h1 : sigma4 q * q * t0 ≤ sigma4 q * q * (r - 2) := Nat.mul_le_mul_left _ ht0_le_rm2
    have h2 : sigma4 q * q * t0 * t0 ≤ sigma4 q * q * (r - 2) * (r - 2) := Nat.mul_le_mul h1 ht0_le_rm2
    omega
  refine ⟨?_, ?_⟩
  · intro hfail2
    exact (gp_edge_type2_iff_local_odd_root p q r hp hp4 hq_odd hr hr3 hr_lt hr_nqr hfail2).mpr
      ⟨t0, ht0_odd, ht0_pos, ht0_lt, hc0_lt, hsum0⟩
  · intro hfail
    exact (gp_edge_iff_local_odd_root p q r hp hp4 hq_odd hr hr3 hr_lt hr_nqr hfail).mpr
      ⟨t0, ht0_odd, ht0_pos, ht0_lt, hc0_lt, hsum0⟩

/-- Fast concrete primality & non-residue helpers for small certificates. -/
def noOddDivInRange (n k fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 => (n % k != 0) && noOddDivInRange n (k + 2) fuel'

theorem isPrime_of_noOddDiv_sqrt (p B : Nat) (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hsq : p < (3 + 2 * B) * (3 + 2 * B))
    (hno : noOddDivInRange p 3 B = true) : IsPrime p := by
  have hrange : ∀ k fuel : Nat, noOddDivInRange p k fuel = true → k % 2 = 1 →
      ∀ d : Nat, d % 2 = 1 → k ≤ d → d < k + 2 * fuel → ¬ (d ∣ p) := by
    intro k fuel hnd hk_odd d hd_odd hkd hdlt
    induction fuel generalizing k with
    | zero => omega
    | succ fuel' ih =>
      unfold noOddDivInRange at hnd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
      by_cases hdk : d = k
      · subst hdk; intro hdvd; exact hnd.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (k + 2) hnd.2 (by omega) (by omega) (by omega)
  have hnodiv := hrange 3 B hno (by decide)
  refine ⟨by omega, ?_⟩
  intro d ⟨q, hq⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hd_odd : d % 2 = 1 := by
        by_cases hd2 : d % 2 = 0
        · have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hd2]; simp
          omega
        · omega
      have hq_odd : q % 2 = 1 := by
        by_cases hq2 : q % 2 = 0
        · have : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hq2]; simp
          omega
        · omega
      have hd_ge3 : 3 ≤ d := by omega
      have hq_ge3 : 3 ≤ q := by
        by_cases hq1 : q = 1
        · subst hq1; rw [Nat.mul_one] at hq; exact absurd hq.symm hdp
        · omega
      by_cases hd_lt : d < 3 + 2 * B
      · exact hnodiv d hd_odd hd_ge3 hd_lt ⟨q, hq⟩
      · by_cases hq_lt : q < 3 + 2 * B
        · exact hnodiv q hq_odd hq_ge3 hq_lt ⟨d, by rw [Nat.mul_comm]; exact hq⟩
        · have : (3 + 2 * B) * (3 + 2 * B) ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
          omega

theorem not_isQR_of_reciprocity_bool (p r : Nat) (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (hne : p ≠ r) (hpos : 0 < p % r)
    (hb : isPosQRBool r (p % r) = false) : ¬ IsQR p r := by
  rw [(quadratic_reciprocity_init p r hp hr (by have := hp.1; omega) hr3 hne).2 hp4]
  intro ⟨u, hur, husq⟩
  have hrmod : IsQR r (p % r) := ⟨u, hur, by rw [Nat.mod_mod, husq]⟩
  have ht := (isPosQRBool_iff_IsQR r (p % r) hr hpos (Nat.mod_lt _ (by omega))).mpr hrmod
  rw [hb] at ht; contradiction


/-- Theorem 20: General Automatic-Divisor Sink Theorem (without factoring `x_t = (p + c) / 4`!) —
    Given any known divisor `g ∣ (p + c) / 4` (e.g. from `p mod (4 * g)`) and any `d ∣ g * g`:
    - If `(p + 4 * d) % c = 0`, then `GpSourceSuccessTypeII p q t` (and `GpSourceSuccess p q t`) holds!
    - If `(p * p + 4 * d) % c = 0`, then `GpSourceSuccess p q t` holds! -/
theorem auto_divisor_sink_sound (p q t g d : Nat)
    (hp4 : p % 4 = 1) (hq_odd : q % 2 = 1) (ht_odd : t % 2 = 1)
    (hd0 : 0 < d) (hg_dvd : g ∣ (p + sigma4 q * q * t * t) / 4) (hd_g2 : d ∣ g * g) :
    ((p + 4 * d) % (sigma4 q * q * t * t) = 0 → GpSourceSuccessTypeII p q t) ∧
    ((p * p + 4 * d) % (sigma4 q * q * t * t) = 0 → GpSourceSuccess p q t) := by
  let c := sigma4 q * q * t * t
  let x := (p + c) / 4
  have hc_odd : c % 2 = 1 := by
    have hsig_odd : sigma4 q % 2 = 1 := by unfold sigma4; split <;> decide
    have h1 : (sigma4 q * q) % 2 = 1 := by rw [Nat.mul_mod, hsig_odd, hq_odd]
    have h2 : (t * t) % 2 = 1 := by rw [Nat.mul_mod, ht_odd]
    have hm : c = (sigma4 q * q) * (t * t) := by dsimp only [c]; ac_rfl
    rw [hm, Nat.mul_mod, h1, h2]
  have hc4_cop : c.Coprime 4 := by
    have hd : Nat.gcd c 4 ∣ 4 := Nat.gcd_dvd_right c 4
    have hgc : Nat.gcd c 4 ∣ c := Nat.gcd_dvd_left c 4
    by_cases hg1 : Nat.gcd c 4 = 1
    · exact hg1
    · exfalso
      have hg_le : Nat.gcd c 4 ≤ 4 := Nat.le_of_dvd (by decide) hd
      have hg_pos : 0 < Nat.gcd c 4 := Nat.gcd_pos_of_pos_right c (by decide)
      have : Nat.gcd c 4 = 2 ∨ Nat.gcd c 4 = 3 ∨ Nat.gcd c 4 = 4 := by omega
      rcases this with heq | heq | heq
      · have h2c : 2 ∣ c := by rw [← heq]; exact hgc
        rcases h2c with ⟨k, hk⟩; omega
      · have h3_4 : 3 ∣ 4 := by rw [← heq]; exact hd
        rcases h3_4 with ⟨k, hk⟩; omega
      · have h4c : 4 ∣ c := by rw [← heq]; exact hgc
        rcases h4c with ⟨k, hk⟩; omega
  have h4x : 4 * x = p + c := by
    have := sig_q_mul_t2_mod4 p q t hp4 hq_odd ht_odd
    dsimp only [x, c]; omega
  have hd_x2 : d ∣ x * x := by
    rcases hg_dvd with ⟨kx, hkx⟩
    have hg2_x2 : g * g ∣ x * x := ⟨kx * kx, by dsimp only [x]; rw [hkx]; ac_rfl⟩
    exact Nat.dvd_trans hd_g2 hg2_x2
  refine ⟨?_, ?_⟩
  · intro hII
    refine ⟨d, hd0, hd_x2, ?_⟩
    change (d + x) % c = 0
    have hc_dvd_4dx : c ∣ 4 * (d + x) := by
      have hlin : 4 * (d + x) = (p + 4 * d) + c := by rw [Nat.mul_add, h4x]; omega
      rcases Nat.dvd_of_mod_eq_zero hII with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [hlin, hk, Nat.mul_add, Nat.mul_one]
    exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left hc4_cop hc_dvd_4dx)
  · intro hI
    refine ⟨d, hd0, hd_x2, Or.inr ?_⟩
    change (d + p * x) % c = 0
    have hc_dvd_4dpx : c ∣ 4 * (d + p * x) := by
      have hlin : 4 * (d + p * x) = (p * p + 4 * d) + c * p := by
        rw [Nat.mul_add]
        have : 4 * (p * x) = p * (4 * x) := by ac_rfl
        rw [this, h4x, Nat.mul_add, Nat.mul_comm p c]; omega
      rcases Nat.dvd_of_mod_eq_zero hI with ⟨k, hk⟩
      refine ⟨k + p, ?_⟩
      rw [hlin, hk, Nat.mul_add]
    exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.dvd_of_dvd_mul_left hc4_cop hc_dvd_4dpx)

private theorem div4_dvd6_of_mod8_mod3 (p : Nat) (hp8 : p % 8 = 1) (hp3 : p % 3 = 1) :
    6 ∣ (p + 23) / 4 := ⟨(p + 23) / 24, by omega⟩

private theorem div4_dvd12_of_mod16_mod3 (p : Nat) (h16 : p % 16 = 9) (hp3 : p % 3 = 1) :
    12 ∣ (p + 23) / 4 := ⟨(p + 23) / 48, by omega⟩

private theorem div4_dvd18_of_mod8_mod9 (p : Nat) (hp8 : p % 8 = 1) (h9 : p % 9 = 4) :
    18 ∣ (p + 23) / 4 := ⟨(p + 23) / 72, by omega⟩

private theorem add_k_mod23_zero (p r k : Nat) (hr23 : r < 23) (hpr : p % 23 = r) (hrk : (r + k) % 23 = 0) :
    (p + k) % 23 = 0 := by
  have hrm : r % 23 = r := Nat.mod_eq_of_lt hr23
  rw [Nat.add_mod p k 23, hpr, ← hrm, ← Nat.add_mod r k 23, hrk]

private theorem mod23_qnr_cases (r : Nat) (hr0 : 0 < r) (hr23 : r < 23) (hb : isPosQRBool 23 r = false) :
    r = 5 ∨ r = 7 ∨ r = 10 ∨ r = 11 ∨ r = 14 ∨
    r = 15 ∨ r = 17 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 := by
  have hall :
      r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
      r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨
      r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨
      r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 := by omega
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · revert hb; decide
  · revert hb; decide
  · revert hb; decide
  · revert hb; decide
  · exact Or.inl rfl
  · revert hb; decide
  · exact Or.inr (Or.inl rfl)
  · revert hb; decide
  · revert hb; decide
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · revert hb; decide
  · revert hb; decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · revert hb; decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · revert hb; decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))

/-- Theorem 21 (Upgraded `1,488 / 1,584 = 93.94%` Universal Type II Sink Theorem at `q = 23, t = 1`, ZERO Mathlib!) —
    For EVERY hard prime `p > 23` with `¬ IsQR p 23`, if ANY ONE of:
      (a) `p % 16 = 9` (covers ALL 11/11 QNR classes mod 23 via `12 ∣ x_1`),
      (b) `p % 23 ≠ 5 ∧ p % 23 ≠ 14` (covers 9/11 QNR classes for ALL hard primes via `6 ∣ x_1`), or
      (c) `p % 9 = 4` (covers BOTH remaining classes `p % 23 = 5` via `d = 108 ∣ 18^2` and `p % 23 = 14` via `d = 54 ∣ 18^2`)
    holds (covering exact `31/33 = 1,488 / 1,584 = 93.94%` of all hard primes with `(23/p) = -1`,
    closing the `24/1,584` gap noted in Part 2 `>>18`/`>>20`!),
    then `GpSourceSuccessTypeII p 23 1` holds unconditionally! -/
theorem vertex23_type2_universal_sink_1488 (p : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (hp_gt : 23 < p) (hnqr23 : ¬ IsQR p 23)
    (hcond : p % 16 = 9 ∨ (p % 23 ≠ 5 ∧ p % 23 ≠ 14) ∨ p % 9 = 4) :
    GpSourceSuccessTypeII p 23 1 := by
  rcases hard_mod840_local_residues p hh with ⟨hp8, hp3, _, _⟩
  have hp4 : p % 4 = 1 := by omega
  have hp23 : IsPrime 23 := isPrime_of_noOddDiv_sqrt 23 1 (by decide) (by decide) (by decide) (by decide)
  have hnqr_mod23 : ¬ IsQR 23 (p % 23) := by
    intro ⟨u, hur, husq⟩; rw [Nat.mod_mod] at husq
    exact hnqr23 ((quadratic_reciprocity_init p 23 hp hp23 (by omega) (by decide) (by omega)).2 hp4 |>.mpr ⟨u, hur, husq⟩)
  have hp_mod23_pos : 0 < p % 23 := by
    by_cases h0 : p % 23 = 0
    · rcases hp.2 23 (Nat.dvd_of_mod_eq_zero h0) with h1 | hpeq <;> omega
    · omega
  have hbool_false : isPosQRBool 23 (p % 23) = false := by
    cases hb : isPosQRBool 23 (p % 23) with
    | false => rfl
    | true => exact absurd ((isPosQRBool_iff_IsQR 23 (p % 23) hp23 hp_mod23_pos (Nat.mod_lt _ (by decide))).mp hb) hnqr_mod23
  have hqnr11 := mod23_qnr_cases (p % 23) hp_mod23_pos (Nat.mod_lt _ (by decide)) hbool_false
  have hsig23 : sigma4 23 * 23 * 1 * 1 = 23 := rfl
  have hg6 : 6 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
    rw [hsig23]; exact div4_dvd6_of_mod8_mod3 p hp8 hp3
  rcases hqnr11 with h5 | h7 | h10 | h11 | h14 | h15 | h17 | h19 | h20 | h21 | h22
  · rcases hcond with h16 | ⟨hn5, _⟩ | hp9_4
    · have hg12 : 12 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
        rw [hsig23]; exact div4_dvd12_of_mod16_mod3 p h16 hp3
      exact (auto_divisor_sink_sound p 23 1 12 16 hp4 (by decide) (by decide) (by decide) hg12 ⟨9, by decide⟩).1
        (by rw [hsig23]; exact add_k_mod23_zero p 5 64 (by decide) h5 (by decide))
    · exact absurd h5 hn5
    · have hg18 : 18 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
        rw [hsig23]; exact div4_dvd18_of_mod8_mod9 p hp8 hp9_4
      exact (auto_divisor_sink_sound p 23 1 18 108 hp4 (by decide) (by decide) (by decide) hg18 ⟨3, by decide⟩).1
        (by rw [hsig23]; exact add_k_mod23_zero p 5 432 (by decide) h5 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 4 hp4 (by decide) (by decide) (by decide) hg6 ⟨9, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 7 16 (by decide) h7 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 9 hp4 (by decide) (by decide) (by decide) hg6 ⟨4, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 10 36 (by decide) h10 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 3 hp4 (by decide) (by decide) (by decide) hg6 ⟨12, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 11 12 (by decide) h11 (by decide))
  · rcases hcond with h16 | ⟨_, hn14⟩ | hp9_4
    · have hg12 : 12 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
        rw [hsig23]; exact div4_dvd12_of_mod16_mod3 p h16 hp3
      exact (auto_divisor_sink_sound p 23 1 12 8 hp4 (by decide) (by decide) (by decide) hg12 ⟨18, by decide⟩).1
        (by rw [hsig23]; exact add_k_mod23_zero p 14 32 (by decide) h14 (by decide))
    · exact absurd h14 hn14
    · have hg18 : 18 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
        rw [hsig23]; exact div4_dvd18_of_mod8_mod9 p hp8 hp9_4
      exact (auto_divisor_sink_sound p 23 1 18 54 hp4 (by decide) (by decide) (by decide) hg18 ⟨6, by decide⟩).1
        (by rw [hsig23]; exact add_k_mod23_zero p 14 216 (by decide) h14 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 2 hp4 (by decide) (by decide) (by decide) hg6 ⟨18, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 15 8 (by decide) h15 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 36 hp4 (by decide) (by decide) (by decide) hg6 ⟨1, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 17 144 (by decide) h17 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 1 hp4 (by decide) (by decide) (by decide) hg6 ⟨36, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 19 4 (by decide) h19 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 18 hp4 (by decide) (by decide) (by decide) hg6 ⟨2, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 20 72 (by decide) h20 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 12 hp4 (by decide) (by decide) (by decide) hg6 ⟨3, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 21 48 (by decide) h21 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 6 hp4 (by decide) (by decide) (by decide) hg6 ⟨6, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 22 24 (by decide) h22 (by decide))

/-- Helper to check concrete `¬ IsQR r a` via `isPosQRBool r a = false`. -/
theorem not_isQR_of_bool_false (r a : Nat) (hr : IsPrime r) (ha0 : 0 < a) (har : a < r)
    (hb : isPosQRBool r a = false) : ¬ IsQR r a := by
  intro hqr
  have ht := (isPosQRBool_iff_IsQR r a hr ha0 har).mpr hqr
  rw [hb] at ht; contradiction


/-! ### Section 5: 2nd Supplementary Law & Complete Pure-`Init` Jacobi Symbol + Full Reciprocity (Zero Mathlib!) -/

theorem sum1_gt_eq_sub (m Q : Nat) :
    sum1 m (fun x => if Q < x then 1 else 0) = m - Q := by
  induction m with
  | zero => simp [sum1]
  | succ m' ih =>
    simp only [sum1, ih]
    split <;> omega

/-- Theorem 24 (2nd Supplementary Law in Pure `Init`):
    For every odd prime `p`, `IsQR p 2 ↔ p % 8 = 1 ∨ p % 8 = 7`. -/
theorem second_supplementary_init (p : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    IsQR p 2 ↔ p % 8 = 1 ∨ p % 8 = 7 := by
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
    · omega
  rw [(euler_criterion_and_gauss_lemma_init p 2 hp hp_odd (by decide) (by omega)).2.2]
  have hmu : gaussMu p 2 = (p - 1) / 2 - (p - 1) / 4 := by
    unfold gaussMu
    have hcg : sum1 ((p - 1) / 2) (gaussEps p 2) =
        sum1 ((p - 1) / 2) (fun x => if (p - 1) / 4 < x then 1 else 0) := by
      apply sum1_congr
      intro x hx1 hxh
      unfold gaussEps
      have h2x_lt : 2 * x < p := by omega
      rw [Nat.mod_eq_of_lt h2x_lt]
      by_cases hgt : (p - 1) / 2 < 2 * x
      · have hq : (p - 1) / 4 < x := by omega
        simp [hgt, hq]
      · have hq : ¬ ((p - 1) / 4 < x) := by omega
        simp [hgt, hq]
    rw [hcg, sum1_gt_eq_sub]
  rw [hmu]
  omega

/-- Pure-`Init` Legendre symbol `(a / p) ∈ {-1, 0, 1}` for odd primes `p`. -/
def legendreInit (a p : Nat) : Int :=
  if a % p = 0 then 0 else if isPosQRBool p (a % p) then 1 else -1

theorem legendreInit_mod (a p : Nat) : legendreInit (a % p) p = legendreInit a p := by
  unfold legendreInit; rw [Nat.mod_mod]

theorem legendreInit_eq_zero_iff (a p : Nat) : legendreInit a p = 0 ↔ a % p = 0 := by
  unfold legendreInit
  split
  · next h0 => simp [h0]
  · next hne =>
    split <;> simp [hne]

theorem legendreInit_eq_one_iff (a p : Nat) (hp : IsPrime p) (hnd : a % p ≠ 0) :
    legendreInit a p = 1 ↔ IsQR p a := by
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < a % p := by omega
  have hlt : a % p < p := Nat.mod_lt _ (by omega)
  unfold legendreInit
  simp only [hnd, ↓reduceIte]
  have hisqr_mod : IsQR p (a % p) ↔ IsQR p a := by
    constructor
    · rintro ⟨r, hr, hsq⟩; rw [Nat.mod_mod] at hsq; exact ⟨r, hr, hsq⟩
    · rintro ⟨r, hr, hsq⟩; exact ⟨r, hr, by rw [Nat.mod_mod, hsq]⟩
  rw [← hisqr_mod, ← isPosQRBool_iff_IsQR p (a % p) hp hpos hlt]
  cases isPosQRBool p (a % p) <;> decide

theorem legendreInit_eq_neg_one_iff (a p : Nat) (hp : IsPrime p) (hnd : a % p ≠ 0) :
    legendreInit a p = -1 ↔ ¬ IsQR p a := by
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < a % p := by omega
  have hlt : a % p < p := Nat.mod_lt _ (by omega)
  unfold legendreInit
  simp only [hnd, ↓reduceIte]
  have hisqr_mod : IsQR p (a % p) ↔ IsQR p a := by
    constructor
    · rintro ⟨r, hr, hsq⟩; rw [Nat.mod_mod] at hsq; exact ⟨r, hr, hsq⟩
    · rintro ⟨r, hr, hsq⟩; exact ⟨r, hr, by rw [Nat.mod_mod, hsq]⟩
  rw [← hisqr_mod, ← isPosQRBool_iff_IsQR p (a % p) hp hpos hlt]
  cases isPosQRBool p (a % p) <;> decide

theorem legendreInit_one (p : Nat) (hp : IsPrime p) : legendreInit 1 p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hnd : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact (legendreInit_eq_one_iff 1 p hp hnd).mpr ⟨1, by omega, by simp⟩

theorem legendreInit_neg_one (p : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    legendreInit (p - 1) p = if p % 4 = 1 then 1 else -1 := by
  have hnd : (p - 1) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h4 : p % 4 = 1
  · simp only [h4, ↓reduceIte]
    exact (legendreInit_eq_one_iff (p - 1) p hp hnd).mpr ((first_supplementary_and_nonqr_mul_init p hp hp3).1.mpr h4)
  · simp only [h4, ↓reduceIte]
    exact (legendreInit_eq_neg_one_iff (p - 1) p hp hnd).mpr (fun h => h4 ((first_supplementary_and_nonqr_mul_init p hp hp3).1.mp h))

theorem legendreInit_two (p : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    legendreInit 2 p = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hnd : 2 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · simp only [h8, ↓reduceIte]
    exact (legendreInit_eq_one_iff 2 p hp hnd).mpr ((second_supplementary_init p hp hp3).mpr h8)
  · simp only [h8, ↓reduceIte]
    exact (legendreInit_eq_neg_one_iff 2 p hp hnd).mpr (fun h => h8 ((second_supplementary_init p hp hp3).mp h))

theorem legendreInit_mul (a b p : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p) :
    legendreInit (a * b) p = legendreInit a p * legendreInit b p := by
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
    · omega
  by_cases ha0 : a % p = 0
  · have hab0 : (a * b) % p = 0 := by rw [Nat.mul_mod, ha0]; simp
    rw [(legendreInit_eq_zero_iff (a * b) p).mpr hab0, (legendreInit_eq_zero_iff a p).mpr ha0, Int.zero_mul]
  · by_cases hb0 : b % p = 0
    · have hab0 : (a * b) % p = 0 := by rw [Nat.mul_mod, hb0]; simp
      rw [(legendreInit_eq_zero_iff (a * b) p).mpr hab0, (legendreInit_eq_zero_iff b p).mpr hb0, Int.mul_zero]
    · have hab0 : (a * b) % p ≠ 0 := by
        intro h0
        rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with hda | hdb
        · exact ha0 (Nat.mod_eq_zero_of_dvd hda)
        · exact hb0 (Nat.mod_eq_zero_of_dvd hdb)
      have ha_pos : 0 < a % p := by omega
      have hb_pos : 0 < b % p := by omega
      have ha_lt : a % p < p := Nat.mod_lt _ (by omega)
      have hb_lt : b % p < p := Nat.mod_lt _ (by omega)
      have hab_pos : 0 < (a * b) % p := by omega
      have hab_lt : (a * b) % p < p := Nat.mod_lt _ (by omega)
      have hpow_mul : ∀ x y k : Nat, (x * y) ^ k = x ^ k * y ^ k := by
        intro x y k; induction k with
        | zero => simp
        | succ k' ih => rw [Nat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ]; ac_rfl
      have hpow_mod : ∀ x k : Nat, ((x % p) ^ k) % p = (x ^ k) % p := by
        intro x k; induction k with
        | zero => simp
        | succ k' ih =>
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mul_mod (x ^ k'), Nat.mod_mod, ← Nat.mul_mod]
      have hqr_mod : ∀ x : Nat, IsQR p (x % p) ↔ IsQR p x := fun x =>
        ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, by rw [Nat.mod_mod] at h; exact h⟩,
         fun ⟨r, hr, h⟩ => ⟨r, hr, by rw [Nat.mod_mod, h]⟩⟩
      by_cases ha : IsQR p a <;> by_cases hb : IsQR p b
      · have hab : IsQR p (a * b) := isQR_mul p a b hp ha hb
        rw [(legendreInit_eq_one_iff (a * b) p hp hab0).mpr hab,
            (legendreInit_eq_one_iff a p hp ha0).mpr ha,
            (legendreInit_eq_one_iff b p hp hb0).mpr hb]; decide
      · have hna : ¬ IsQR p (a * b) := by
          intro hab
          have h1 := (euler_criterion_and_gauss_lemma_init p (a % p) hp hp_odd ha_pos ha_lt).1.mp ((hqr_mod a).mpr ha)
          have h2 := (euler_criterion_and_gauss_lemma_init p (b % p) hp hp_odd hb_pos hb_lt).2.1.mp (fun h => hb ((hqr_mod b).mp h))
          have h3 := (euler_criterion_and_gauss_lemma_init p ((a * b) % p) hp hp_odd hab_pos hab_lt).1.mp ((hqr_mod (a * b)).mpr hab)
          rw [hpow_mod] at h1 h2 h3
          rw [hpow_mul, Nat.mul_mod, h1, h2, Nat.one_mul, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at h3
          omega
        rw [(legendreInit_eq_neg_one_iff (a * b) p hp hab0).mpr hna,
            (legendreInit_eq_one_iff a p hp ha0).mpr ha,
            (legendreInit_eq_neg_one_iff b p hp hb0).mpr hb]; decide
      · have hna : ¬ IsQR p (a * b) := by
          intro hab
          have h1 := (euler_criterion_and_gauss_lemma_init p (a % p) hp hp_odd ha_pos ha_lt).2.1.mp (fun h => ha ((hqr_mod a).mp h))
          have h2 := (euler_criterion_and_gauss_lemma_init p (b % p) hp hp_odd hb_pos hb_lt).1.mp ((hqr_mod b).mpr hb)
          have h3 := (euler_criterion_and_gauss_lemma_init p ((a * b) % p) hp hp_odd hab_pos hab_lt).1.mp ((hqr_mod (a * b)).mpr hab)
          rw [hpow_mod] at h1 h2 h3
          rw [hpow_mul, Nat.mul_mod, h1, h2, Nat.mul_one, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at h3
          omega
        rw [(legendreInit_eq_neg_one_iff (a * b) p hp hab0).mpr hna,
            (legendreInit_eq_neg_one_iff a p hp ha0).mpr ha,
            (legendreInit_eq_one_iff b p hp hb0).mpr hb]; decide
      · have hab : IsQR p (a * b) := by
          have hq := (first_supplementary_and_nonqr_mul_init p hp hp3).2
            (a % p) (b % p) ha_pos ha_lt hb_pos hb_lt (fun h => ha ((hqr_mod a).mp h)) (fun h => hb ((hqr_mod b).mp h))
          rcases hq with ⟨r, hr, hsq⟩
          refine ⟨r, hr, ?_⟩
          rw [Nat.mod_mod, ← Nat.mul_mod] at hsq
          exact hsq
        rw [(legendreInit_eq_one_iff (a * b) p hp hab0).mpr hab,
            (legendreInit_eq_neg_one_iff a p hp ha0).mpr ha,
            (legendreInit_eq_neg_one_iff b p hp hb0).mpr hb]; decide

theorem legendreInit_reciprocity (p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hne : p ≠ q) :
    legendreInit p q * legendreInit q p = if p % 4 = 1 ∨ q % 4 = 1 then 1 else -1 := by
  have hpq : p % q ≠ 0 := by
    intro h0; rcases hp.2 q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hqp : q % p ≠ 0 := by
    intro h0; rcases hq.2 p (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hqr := quadratic_reciprocity_init p q hp hq hp3 hq3 hne
  by_cases h1 : p % 4 = 1 ∨ q % 4 = 1
  · simp only [h1, ↓reduceIte]
    have hiff : IsQR q p ↔ IsQR p q := by
      rcases h1 with hp4 | hq4
      · exact (hqr.2 hp4).symm
      · exact (quadratic_reciprocity_init q p hq hp hq3 hp3 hne.symm).2 hq4
    by_cases h : IsQR p q
    · rw [(legendreInit_eq_one_iff p q hq hpq).mpr (hiff.mpr h),
          (legendreInit_eq_one_iff q p hp hqp).mpr h]; decide
    · rw [(legendreInit_eq_neg_one_iff p q hq hpq).mpr (fun h' => h (hiff.mp h')),
          (legendreInit_eq_neg_one_iff q p hp hqp).mpr h]; decide
  · simp only [h1, ↓reduceIte]
    have hp_odd : p % 2 = 1 := by
      by_cases h2 : p % 2 = 0
      · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
      · omega
    have hq_odd : q % 2 = 1 := by
      by_cases h2 : q % 2 = 0
      · rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
      · omega
    have hp4 : p % 4 = 3 := by omega
    have hq4 : q % 4 = 3 := by omega
    have hiff : IsQR p q ↔ ¬ IsQR q p := by
      have h := hqr.1; simp [hp4, hq4] at h; exact h
    by_cases h : IsQR q p
    · rw [(legendreInit_eq_one_iff p q hq hpq).mpr h,
          (legendreInit_eq_neg_one_iff q p hp hqp).mpr (fun h' => (hiff.mp h') h)]; decide
    · rw [(legendreInit_eq_neg_one_iff p q hq hpq).mpr h,
          (legendreInit_eq_one_iff q p hp hqp).mpr (hiff.mpr h)]; decide

/-- Least prime divisor of `n >= 2` in pure `Init`. -/
def minPrimeDivAux (n k fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if n % k = 0 then k else minPrimeDivAux n (k + 1) fuel'

def minPrimeDiv (n : Nat) : Nat :=
  if n ≤ 1 then 1 else minPrimeDivAux n 2 n

theorem minPrimeDivAux_spec (n fuel : Nat) :
    ∀ k : Nat, 2 ≤ k → k ≤ n → n ≤ k + fuel →
      (∀ d : Nat, 2 ≤ d → d < k → ¬ (d ∣ n)) →
      k ≤ minPrimeDivAux n k fuel ∧
      minPrimeDivAux n k fuel ≤ n ∧
      minPrimeDivAux n k fuel ∣ n ∧
      (∀ d : Nat, 2 ≤ d → d < minPrimeDivAux n k fuel → ¬ (d ∣ n)) := by
  induction fuel with
  | zero =>
    intro k hk2 hkn hle hno
    have heq : k = n := by omega
    simp only [minPrimeDivAux]
    exact ⟨by omega, Nat.le_refl n, Nat.dvd_refl n, fun d hd2 hdn => hno d hd2 (by omega)⟩
  | succ fuel' ih =>
    intro k hk2 hkn hle hno
    simp only [minPrimeDivAux]
    by_cases h0 : n % k = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨Nat.le_refl k, hkn, Nat.dvd_of_mod_eq_zero h0, hno⟩
    · simp only [h0, ↓reduceIte]
      have hne : k ≠ n := by
        intro heq; subst heq; exact h0 (Nat.mod_self k)
      have hno' : ∀ d : Nat, 2 ≤ d → d < k + 1 → ¬ (d ∣ n) := by
        intro d hd2 hdk hdn
        by_cases hlt : d < k
        · exact hno d hd2 hlt hdn
        · have heq : d = k := by omega
          subst heq; exact h0 (Nat.mod_eq_zero_of_dvd hdn)
      rcases ih (k + 1) (by omega) (by omega) (by omega) hno' with ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, h2, h3, h4⟩

theorem minPrimeDiv_spec (n : Nat) (hn : 2 ≤ n) :
    2 ≤ minPrimeDiv n ∧ minPrimeDiv n ≤ n ∧ minPrimeDiv n ∣ n ∧
    IsPrime (minPrimeDiv n) ∧ (∀ d : Nat, 2 ≤ d → d < minPrimeDiv n → ¬ (d ∣ n)) := by
  have h1 : ¬ (n ≤ 1) := by omega
  unfold minPrimeDiv
  simp only [h1, ↓reduceIte]
  rcases minPrimeDivAux_spec n n 2 (Nat.le_refl 2) hn (by omega) (fun _ h1 h2 => by omega) with
    ⟨hge, hle, hdvd, hmin⟩
  refine ⟨hge, hle, hdvd, ⟨hge, ?_⟩, hmin⟩
  intro d hdm
  have hd_le : d ≤ minPrimeDivAux n 2 n := Nat.le_of_dvd (by omega) hdm
  by_cases hd0 : d = 0
  · subst hd0; rcases hdm with ⟨k, hk⟩; simp at hk; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdlt : d < minPrimeDivAux n 2 n
      · exfalso; exact hmin d (by omega) hdlt (Nat.dvd_trans hdm hdvd)
      · exact Or.inr (by omega)

theorem minPrimeDiv_of_prime (p : Nat) (hp : IsPrime p) : minPrimeDiv p = p := by
  rcases minPrimeDiv_spec p hp.1 with ⟨hge, _, hdvd, _, _⟩
  rcases hp.2 (minPrimeDiv p) hdvd with h1 | heq
  · omega
  · exact heq

theorem minPrimeDiv_eq_of_dvd (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ∣ n) (hpm : minPrimeDiv n ∣ m) : minPrimeDiv m = minPrimeDiv n := by
  rcases minPrimeDiv_spec m hm with ⟨hm2, _, hmd, _, hmmin⟩
  rcases minPrimeDiv_spec n hn with ⟨hn2, _, _, _, hnmin⟩
  have hle1 : minPrimeDiv m ≤ minPrimeDiv n := by
    by_cases hgt : minPrimeDiv n < minPrimeDiv m
    · exact absurd hpm (hmmin (minPrimeDiv n) hn2 hgt)
    · omega
  have hle2 : minPrimeDiv n ≤ minPrimeDiv m := by
    by_cases hgt : minPrimeDiv m < minPrimeDiv n
    · exact absurd (Nat.dvd_trans hmd hmn) (hnmin (minPrimeDiv m) hm2 hgt)
    · omega
  omega

/-- Pure-`Init` Jacobi symbol `(a / n) ∈ {-1, 0, 1}` for odd `n` (via prime-factor product). -/
def jacobiInit (a n : Nat) : Int :=
  if h : n ≤ 1 then 1
  else
    let p := minPrimeDiv n
    have _ : n / p < n := Nat.div_lt_self (by omega) (minPrimeDiv_spec n (by omega)).1
    legendreInit a p * jacobiInit a (n / p)
termination_by n

theorem jacobiInit_one_right (a : Nat) : jacobiInit a 1 = 1 := by
  rw [jacobiInit]; simp

theorem jacobiInit_prime (a p : Nat) (hp : IsPrime p) : jacobiInit a p = legendreInit a p := by
  have hp2 : 2 ≤ p := hp.1
  rw [jacobiInit]
  have hne : ¬ (p ≤ 1) := by omega
  simp only [hne, ↓reduceDIte]
  rw [minPrimeDiv_of_prime p hp, Nat.div_self (by omega), jacobiInit_one_right, Int.mul_one]

theorem jacobiInit_mul_prime (a q k : Nat) (hq : IsPrime q) (hk : 1 ≤ k) :
    jacobiInit a (q * k) = legendreInit a q * jacobiInit a k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hq2 : 2 ≤ q := hq.1
    by_cases hk1 : k = 1
    · subst hk1; rw [Nat.mul_one, jacobiInit_prime a q hq, jacobiInit_one_right, Int.mul_one]
    · have hk2 : 2 ≤ k := by omega
      have hqk2 : 2 ≤ q * k := by
        have := Nat.mul_le_mul hq2 hk2; omega
      have hspec := minPrimeDiv_spec (q * k) hqk2
      rcases (⟨minPrimeDiv (q * k), rfl⟩ : ∃ p, minPrimeDiv (q * k) = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hp_dvd, hp_prime, _⟩
      have hunf : jacobiInit a (q * k) = legendreInit a p * jacobiInit a ((q * k) / p) := by
        conv => lhs; rw [jacobiInit]
        have hne : ¬ (q * k ≤ 1) := by omega
        simp only [hne, ↓reduceDIte, hp_def]
      by_cases hpq : p = q
      · rw [hunf, hpq, Nat.mul_div_cancel_left k (by omega)]
      · have hpk : p ∣ k := by
          rcases prime_dvd_mul hp_prime hp_dvd with h1 | h2
          · rcases hq.2 p h1 with h | h
            · omega
            · exact absurd h hpq
          · exact h2
        have hpm_eq : minPrimeDiv k = p := by
          rw [← hp_def]
          exact minPrimeDiv_eq_of_dvd k (q * k) hk2 hqk2 ⟨q, Nat.mul_comm q k⟩ (by rw [hp_def]; exact hpk)
        rcases hpk with ⟨k', hk'⟩
        have hk'_pos : 1 ≤ k' := by
          cases k' with | zero => simp at hk'; omega | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
        have hk'_lt : k' < k := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hk'_pos
          rw [Nat.one_mul] at this; omega
        have hqkd : (q * k) / p = q * k' := by
          have : q * k = p * (q * k') := by rw [hk']; ac_rfl
          rw [this, Nat.mul_div_cancel_left (q * k') (by omega)]
        have hkd : k / p = k' := by rw [hk', Nat.mul_div_cancel_left k' (by omega)]
        have hunf_k : jacobiInit a k = legendreInit a p * jacobiInit a k' := by
          conv => lhs; rw [jacobiInit]
          have hne : ¬ (k ≤ 1) := by omega
          simp only [hne, ↓reduceDIte, hpm_eq, hkd]
        rw [hunf, hqkd, ih k' hk'_lt hk'_pos, hunf_k]
        rw [← Int.mul_assoc, Int.mul_comm (legendreInit a p) (legendreInit a q), Int.mul_assoc]

theorem jacobiInit_mul_right (a m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    jacobiInit a (m * n) = jacobiInit a m * jacobiInit a n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.one_mul, jacobiInit_one_right, Int.one_mul]
    · have hm2 : 2 ≤ m := by omega
      have hspec := minPrimeDiv_spec m hm2
      rcases (⟨minPrimeDiv m, rfl⟩ : ∃ p, minPrimeDiv m = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpm, hp_prime, _⟩
      rcases hpm with ⟨m', hm'⟩
      have hm'_pos : 1 ≤ m' := by
        cases m' with | zero => simp at hm'; omega | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      have hm'_lt : m' < m := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hm'_pos
        rw [Nat.one_mul] at this; omega
      have hmn_eq : m * n = p * (m' * n) := by rw [hm', Nat.mul_assoc]
      rw [hmn_eq, jacobiInit_mul_prime a p (m' * n) hp_prime (Nat.mul_pos hm'_pos hn),
          ih m' hm'_lt hm'_pos, hm', jacobiInit_mul_prime a p m' hp_prime hm'_pos, Int.mul_assoc]

theorem jacobiInit_mul_left (a b n : Nat) (hn_odd : n % 2 = 1) :
    jacobiInit (a * b) n = jacobiInit a n * jacobiInit b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobiInit_one_right]
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      have hp3 : 3 ≤ p := by
        by_cases h2 : p = 2
        · rw [h2] at hpn; rcases hpn with ⟨k, hk⟩; omega
        · omega
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_pos : 1 ≤ n' := by omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hn'_pos
        rw [Nat.one_mul] at this; omega
      rw [hn', jacobiInit_mul_prime (a * b) p n' hp_prime hn'_pos,
          jacobiInit_mul_prime a p n' hp_prime hn'_pos,
          jacobiInit_mul_prime b p n' hp_prime hn'_pos,
          legendreInit_mul a b p hp_prime hp3, ih n' hn'_lt hn'_odd]
      rw [Int.mul_assoc, Int.mul_assoc]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm (legendreInit b p) (jacobiInit a n'), Int.mul_assoc]

theorem jacobiInit_mod (a b n : Nat) (hmod : a % n = b % n) :
    jacobiInit a n = jacobiInit b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · rw [jacobiInit, jacobiInit]; simp [hn1]
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      rcases hpn with ⟨n', hn'⟩
      have hn'_pos : 1 ≤ n' := by
        cases n' with | zero => simp at hn'; omega | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hn'_pos
        rw [Nat.one_mul] at this; omega
      have hmod_p : a % p = b % p := by
        have h1 : a % (p * n') % p = a % p := Nat.mod_mul_right_mod a p n'
        have h2 : b % (p * n') % p = b % p := Nat.mod_mul_right_mod b p n'
        rw [← hn'] at h1 h2; rw [← h1, hmod, h2]
      have hmod_n' : a % n' = b % n' := by
        have h1 : a % (p * n') % n' = a % n' := Nat.mod_mul_left_mod a p n'
        have h2 : b % (p * n') % n' = b % n' := Nat.mod_mul_left_mod b p n'
        rw [← hn'] at h1 h2; rw [← h1, hmod, h2]
      rw [hn', jacobiInit_mul_prime a p n' hp_prime hn'_pos,
          jacobiInit_mul_prime b p n' hp_prime hn'_pos]
      have hleg : legendreInit a p = legendreInit b p := by
        rw [← legendreInit_mod a p, hmod_p, legendreInit_mod b p]
      rw [hleg, ih n' hn'_lt hmod_n']

theorem jacobiInit_one_left (n : Nat) (hn_odd : n % 2 = 1) : jacobiInit 1 n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact jacobiInit_one_right 1
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < n')
        rw [Nat.one_mul] at this; omega
      rw [hn', jacobiInit_mul_prime 1 p n' hp_prime (by omega), legendreInit_one p hp_prime,
          ih n' hn'_lt hn'_odd]; decide

theorem jacobiInit_sq_eq_one (a n : Nat) (hn_odd : n % 2 = 1) (hcop : a.Coprime n) :
    jacobiInit (a * a) n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact jacobiInit_one_right _
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < n')
        rw [Nat.one_mul] at this; omega
      rw [hn'] at hcop
      have hcop_p : a.Coprime p := Nat.Coprime.coprime_dvd_right ⟨n', rfl⟩ hcop
      have hcop_n' : a.Coprime n' := Nat.Coprime.coprime_dvd_right ⟨p, Nat.mul_comm p n'⟩ hcop
      have ha_nd : (a * a) % p ≠ 0 := by
        intro h0
        rcases prime_dvd_mul hp_prime (Nat.dvd_of_mod_eq_zero h0) with hd | hd <;>
          (have hg : p ∣ Nat.gcd a p := Nat.dvd_gcd hd (Nat.dvd_refl p); rw [hcop_p] at hg; have := Nat.le_of_dvd (by decide) hg; omega)
      have haa_qr : IsQR p (a * a) := ⟨a % p, Nat.mod_lt _ (by omega), by simp only [Nat.mul_mod, Nat.mod_mod]⟩
      rw [hn', jacobiInit_mul_prime (a * a) p n' hp_prime (by omega),
          (legendreInit_eq_one_iff (a * a) p hp_prime ha_nd).mpr haa_qr, ih n' hn'_lt hn'_odd hcop_n']; decide

theorem nat_mul_sub_one_eq (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b - 1 = (a - 1) + (b - 1) * a := by
  have h1 : (b - 1) * a + a = b * a := mul_pred_add_self b a hb
  rw [Nat.mul_comm b a] at h1
  omega

theorem jacobiInit_neg_one (n : Nat) (hn_odd : n % 2 = 1) :
    jacobiInit (n - 1) n = if n % 4 = 1 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobiInit_one_right]
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · rcases hp_prime.2 2 ⟨p / 2, by omega⟩ with h | h
          · omega
          · rw [← h] at hpn; rcases hpn with ⟨k, hk⟩; omega
        · omega
      have hp3 : 3 ≤ p := by omega
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < n')
        rw [Nat.one_mul] at this; omega
      have hmod_p : (n - 1) % p = (p - 1) % p := by
        have h1 : n - 1 = (p - 1) + (n' - 1) * p := by
          rw [hn']; exact nat_mul_sub_one_eq p n' (by omega) (by omega)
        rw [h1, Nat.add_mul_mod_self_right]
      have hmod_n' : (n - 1) % n' = (n' - 1) % n' := by
        have h1 : n - 1 = (n' - 1) + (p - 1) * n' := by
          rw [hn', Nat.mul_comm p n']; exact nat_mul_sub_one_eq n' p (by omega) (by omega)
        rw [h1, Nat.add_mul_mod_self_right]
      have hsplit : jacobiInit (n - 1) n = legendreInit (n - 1) p * jacobiInit (n - 1) n' := by
        calc jacobiInit (n - 1) n = jacobiInit (n - 1) (p * n') := congrArg (jacobiInit (n - 1)) hn'
          _ = legendreInit (n - 1) p * jacobiInit (n - 1) n' := jacobiInit_mul_prime (n - 1) p n' hp_prime (by omega)
      rw [hsplit]
      have hlp : legendreInit (n - 1) p = legendreInit (p - 1) p := by
        rw [← legendreInit_mod, hmod_p, legendreInit_mod]
      rw [hlp, legendreInit_neg_one p hp_prime hp3,
          jacobiInit_mod (n - 1) (n' - 1) n' hmod_n', ih n' hn'_lt hn'_odd, hn']
      have hmod4 : (p * n') % 4 = (p % 4 * (n' % 4)) % 4 := Nat.mul_mod p n' 4
      have hp4c : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hn4c : n' % 4 = 1 ∨ n' % 4 = 3 := by omega
      rcases hp4c with hp4 | hp4 <;> rcases hn4c with hn4 | hn4 <;>
        (rw [hp4, hn4] at hmod4; simp [hp4, hn4, hmod4])

theorem jacobiInit_neg_mod (a b n : Nat) (hn_odd : n % 2 = 1) (hdvd : n ∣ a + b) :
    jacobiInit a n = (if n % 4 = 1 then 1 else -1) * jacobiInit b n := by
  by_cases hn1 : n = 1
  · subst hn1; simp [jacobiInit_one_right]
  · have hmod : a % n = ((n - 1) * b) % n := by
      rcases hdvd with ⟨k, hk⟩
      have hlin : (n - 1) * b + (a + b) = a + b * n := by
        have h1 : (n - 1) * b + b = n * b := mul_pred_add_self n b (by omega)
        rw [Nat.mul_comm b n]; omega
      have h1 : ((n - 1) * b + n * k) % n = ((n - 1) * b) % n := by
        rw [Nat.mul_comm n k]; exact Nat.add_mul_mod_self_right _ _ _
      have h2 : (a + b * n) % n = a % n := Nat.add_mul_mod_self_right _ _ _
      rw [← h2, ← hlin, hk, h1]
    rw [jacobiInit_mod a ((n - 1) * b) n hmod, jacobiInit_mul_left (n - 1) b n hn_odd,
        jacobiInit_neg_one n hn_odd]

theorem jacobiInit_two (n : Nat) (hn_odd : n % 2 = 1) :
    jacobiInit 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [jacobiInit_one_right]
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      have hp_odd : p % 2 = 1 := by
        by_cases h2 : p % 2 = 0
        · rcases hp_prime.2 2 ⟨p / 2, by omega⟩ with h | h
          · omega
          · rw [← h] at hpn; rcases hpn with ⟨k, hk⟩; omega
        · omega
      have hp3 : 3 ≤ p := by omega
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < n')
        rw [Nat.one_mul] at this; omega
      rw [hn', jacobiInit_mul_prime 2 p n' hp_prime (by omega),
          legendreInit_two p hp_prime hp3, ih n' hn'_lt hn'_odd]
      have hmod8 : (p * n') % 8 = (p % 8 * (n' % 8)) % 8 := Nat.mul_mod p n' 8
      have hp8c : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      have hn8c : n' % 8 = 1 ∨ n' % 8 = 3 ∨ n' % 8 = 5 ∨ n' % 8 = 7 := by omega
      rcases hp8c with hp8 | hp8 | hp8 | hp8 <;>
        rcases hn8c with hn8 | hn8 | hn8 | hn8 <;>
        (rw [hp8, hn8] at hmod8; simp [hp8, hn8, hmod8])

/-- Theorem 25 (Complete Pure-`Init` Jacobi Reciprocity Law for ALL Odd Coprime Integers `m, n`):
    `jacobiInit m n * jacobiInit n m = if m % 4 = 1 ∨ n % 4 = 1 then 1 else -1`. -/
theorem jacobiInit_reciprocity (m n : Nat) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (hcop : m.Coprime n) :
    jacobiInit m n * jacobiInit n m = if m % 4 = 1 ∨ n % 4 = 1 then 1 else -1 := by
  -- Induct on `m + n` via `Nat.strongRecOn`
  have hmain : ∀ s m n : Nat, m + n = s → m % 2 = 1 → n % 2 = 1 → m.Coprime n →
      jacobiInit m n * jacobiInit n m = if m % 4 = 1 ∨ n % 4 = 1 then 1 else -1 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro m n hsum hm_odd hn_odd hcop
      by_cases hm1 : m = 1
      · subst hm1; rw [jacobiInit_one_left n hn_odd, jacobiInit_one_right n]; simp
      · by_cases hn1 : n = 1
        · subst hn1; rw [jacobiInit_one_right m, jacobiInit_one_left m hm_odd]; simp
        · have hm2 : 2 ≤ m := by omega
          have hn2 : 2 ≤ n := by omega
          have hspec := minPrimeDiv_spec m hm2
          rcases (⟨minPrimeDiv m, rfl⟩ : ∃ p, minPrimeDiv m = p) with ⟨p, hp_def⟩
          rw [hp_def] at hspec
          rcases hspec with ⟨hp2, _, hpm, hp_prime, _⟩
          have hp_odd : p % 2 = 1 := by
            by_cases h2 : p % 2 = 0
            · rcases hp_prime.2 2 ⟨p / 2, by omega⟩ with h | h
              · omega
              · rw [← h] at hpm; rcases hpm with ⟨k, hk⟩; omega
            · omega
          have hp3 : 3 ≤ p := by omega
          rcases hpm with ⟨m', hm'⟩
          have hm'_odd : m' % 2 = 1 := by
            by_cases h2 : m' % 2 = 0
            · have : (p * m') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
              rw [← hm'] at this; omega
            · omega
          by_cases hm'1 : m' = 1
          · -- `m = p` is prime! Now split `n` into `q * n'`:
            rw [hm'1, Nat.mul_one] at hm'
            have hm_prime : IsPrime m := by rw [hm']; exact hp_prime
            have hm3 : 3 ≤ m := by omega
            have hspecq := minPrimeDiv_spec n hn2
            rcases (⟨minPrimeDiv n, rfl⟩ : ∃ q, minPrimeDiv n = q) with ⟨q, hq_def⟩
            rw [hq_def] at hspecq
            rcases hspecq with ⟨hq2, _, hqn, hq_prime, _⟩
            have hq_odd : q % 2 = 1 := by
              by_cases h2 : q % 2 = 0
              · rcases hq_prime.2 2 ⟨q / 2, by omega⟩ with h | h
                · omega
                · rw [← h] at hqn; rcases hqn with ⟨k, hk⟩; omega
              · omega
            have hq3 : 3 ≤ q := by omega
            rcases hqn with ⟨n', hn'⟩
            have hn'_odd : n' % 2 = 1 := by
              by_cases h2 : n' % 2 = 0
              · have : (q * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
                rw [← hn'] at this; omega
              · omega
            have hne_mq : m ≠ q := by
              intro heq
              have hg : m ∣ Nat.gcd m n := Nat.dvd_gcd (Nat.dvd_refl m) ⟨n', by rw [heq]; exact hn'⟩
              rw [hcop] at hg; have := Nat.le_of_dvd (by decide) hg; omega
            have hcop_n' : m.Coprime n' := by
              rw [hn'] at hcop; exact Nat.Coprime.coprime_dvd_right ⟨q, Nat.mul_comm q n'⟩ hcop
            have hn'_lt : n' < n := by
              have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) (by omega : 0 < n')
              rw [Nat.one_mul] at this; omega
            have hrec := ih (m + n') (by omega) m n' rfl hm_odd hn'_odd hcop_n'
            rw [hn', jacobiInit_mul_prime m q n' hq_prime (by omega),
                jacobiInit_mul_left q n' m hm_odd, jacobiInit_prime q m hm_prime]
            have hrearr : (legendreInit m q * jacobiInit m n') * (legendreInit q m * jacobiInit n' m) =
                (legendreInit m q * legendreInit q m) * (jacobiInit m n' * jacobiInit n' m) := by
              rw [Int.mul_assoc, Int.mul_assoc]; congr 1
              rw [← Int.mul_assoc, Int.mul_comm (jacobiInit m n') (legendreInit q m), Int.mul_assoc]
            rw [hrearr, legendreInit_reciprocity m q hm_prime hq_prime hm3 hq3 hne_mq, hrec]
            have hmod4 : (q * n') % 4 = (q % 4 * (n' % 4)) % 4 := Nat.mul_mod q n' 4
            have hm4c : m % 4 = 1 ∨ m % 4 = 3 := by omega
            have hq4c : q % 4 = 1 ∨ q % 4 = 3 := by omega
            have hn4c : n' % 4 = 1 ∨ n' % 4 = 3 := by omega
            rcases hm4c with hm4 | hm4 <;> rcases hq4c with hq4 | hq4 <;> rcases hn4c with hn4 | hn4 <;>
              (rw [hq4, hn4] at hmod4; simp [hm4, hq4, hn4, hmod4])
          · -- `m = p * m'` with `m' >= 3`, so both `p < m` and `m' < m`!
            have hm'3 : 3 ≤ m' := by omega
            have hp_lt : p < m := by
              have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < m') (by omega : 0 < p)
              rw [Nat.mul_one] at this; omega
            have hm'_lt : m' < m := by
              have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < m')
              rw [Nat.one_mul] at this; omega
            rw [hm'] at hcop
            have hcop_p : p.Coprime n := Nat.Coprime.coprime_dvd_left ⟨m', rfl⟩ hcop
            have hcop_m' : m'.Coprime n := Nat.Coprime.coprime_dvd_left ⟨p, Nat.mul_comm p m'⟩ hcop
            have hrec1 := ih (p + n) (by omega) p n rfl hp_odd hn_odd hcop_p
            have hrec2 := ih (m' + n) (by omega) m' n rfl hm'_odd hn_odd hcop_m'
            rw [hm', jacobiInit_mul_left p m' n hn_odd,
                jacobiInit_mul_prime n p m' hp_prime (by omega), ← jacobiInit_prime n p hp_prime]
            have hrearr : (jacobiInit p n * jacobiInit m' n) * (jacobiInit n p * jacobiInit n m') =
                (jacobiInit p n * jacobiInit n p) * (jacobiInit m' n * jacobiInit n m') := by
              rw [Int.mul_assoc, Int.mul_assoc]; congr 1
              rw [← Int.mul_assoc, Int.mul_comm (jacobiInit m' n) (jacobiInit n p), Int.mul_assoc]
            rw [hrearr, hrec1, hrec2]
            have hmod4 : (p * m') % 4 = (p % 4 * (m' % 4)) % 4 := Nat.mul_mod p m' 4
            have hp4c : p % 4 = 1 ∨ p % 4 = 3 := by omega
            have hm4c : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
            have hn4c : n % 4 = 1 ∨ n % 4 = 3 := by omega
            rcases hp4c with hp4 | hp4 <;> rcases hm4c with hm4 | hm4 <;> rcases hn4c with hn4 | hn4 <;>
              (rw [hp4, hm4] at hmod4; simp [hp4, hm4, hn4, hmod4])
  exact hmain (m + n) m n rfl hm_odd hn_odd hcop

theorem jacobiInit_eq_of_mod4_one (m n : Nat) (hm_odd : m % 2 = 1) (hn_odd : n % 2 = 1)
    (hcop : m.Coprime n) (h4 : m % 4 = 1 ∨ n % 4 = 1) :
    jacobiInit m n = jacobiInit n m := by
  have hrec := jacobiInit_reciprocity m n hm_odd hn_odd hcop
  simp only [h4, ↓reduceIte] at hrec
  have hval : ∀ x y : Int, x * y = 1 → x = y := by
    intro x y hxy
    have hna : x.natAbs * y.natAbs = 1 := by rw [← Int.natAbs_mul, hxy]; rfl
    have hx1 : x.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hna
    cases x with
    | ofNat k =>
      simp [Int.natAbs] at hx1; subst hx1
      have : (1 : Int) * y = 1 := hxy
      rw [Int.one_mul] at this; exact this.symm
    | negSucc k =>
      simp [Int.natAbs] at hx1
      have hk0 : k = 0 := by omega
      subst hk0
      have : (-1 : Int) * y = 1 := hxy
      omega
  exact hval _ _ hrec

theorem jacobiInit_eq_neg_of_mod4_three (m n : Nat) (hm4 : m % 4 = 3) (hn4 : n % 4 = 3)
    (hcop : m.Coprime n) :
    jacobiInit m n = -jacobiInit n m := by
  have hrec := jacobiInit_reciprocity m n (by omega) (by omega) hcop
  have hne : ¬ (m % 4 = 1 ∨ n % 4 = 1) := by omega
  simp only [hne, ↓reduceIte] at hrec
  have hval : ∀ x y : Int, x * y = -1 → x = -y := by
    intro x y hxy
    have hna : x.natAbs * y.natAbs = 1 := by rw [← Int.natAbs_mul, hxy]; rfl
    have hx1 : x.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hna
    cases x with
    | ofNat k =>
      simp [Int.natAbs] at hx1; subst hx1
      have : (1 : Int) * y = -1 := hxy
      rw [Int.one_mul] at this
      rw [this]; decide
    | negSucc k =>
      simp [Int.natAbs] at hx1
      have hk0 : k = 0 := by omega
      subst hk0
      have : (-1 : Int) * y = -1 := hxy
      omega
  exact hval _ _ hrec


/-! ### Section 6: Pure-`Init` Type II Divisor Equivalence, Sharpened Sign Laws (`n % 4 = 1`),
    Column Sign Law `(f / n) = -(t / d)`, and Odd-Square `K_d` Total-Emptiness (Zero Mathlib!) -/

theorem dvd_of_dvd_add_left {g x y : Nat} (hx : g ∣ x) (hxy : g ∣ x + y) : g ∣ y := by
  rcases hx with ⟨a, rfl⟩
  rcases hxy with ⟨b, hb⟩
  exact ⟨b - a, by rw [Nat.mul_sub_left_distrib]; omega⟩

theorem coprime_of_dvd_mul_add {a b c d : Nat} (hcop : a.Coprime b) (hdvd : c ∣ d * a + b) :
    c.Coprime a := by
  have hg_c : Nat.gcd c a ∣ c := Nat.gcd_dvd_left c a
  have hg_a : Nat.gcd c a ∣ a := Nat.gcd_dvd_right c a
  have hg_da : Nat.gcd c a ∣ d * a := Nat.dvd_trans hg_a ⟨d, Nat.mul_comm d a⟩
  have hg_b : Nat.gcd c a ∣ b := dvd_of_dvd_add_left hg_da (Nat.dvd_trans hg_c hdvd)
  have hg_ab : Nat.gcd c a ∣ Nat.gcd a b := Nat.dvd_gcd hg_a hg_b
  rw [hcop] at hg_ab
  exact Nat.eq_one_of_dvd_one hg_ab

theorem jacobiInit_val_pm1 (a n : Nat) (hn_odd : n % 2 = 1) (hcop : a.Coprime n) :
    jacobiInit a n = 1 ∨ jacobiInit a n = -1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact Or.inl (jacobiInit_one_right a)
    · have hn2 : 2 ≤ n := by omega
      have hspec := minPrimeDiv_spec n hn2
      rcases (⟨minPrimeDiv n, rfl⟩ : ∃ p, minPrimeDiv n = p) with ⟨p, hp_def⟩
      rw [hp_def] at hspec
      rcases hspec with ⟨hp2, _, hpn, hp_prime, _⟩
      rcases hpn with ⟨n', hn'⟩
      have hn'_odd : n' % 2 = 1 := by
        by_cases h2 : n' % 2 = 0
        · have : (p * n') % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
          rw [← hn'] at this; omega
        · omega
      have hn'_lt : n' < n := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < n')
        rw [Nat.one_mul] at this; omega
      rw [hn'] at hcop
      have hcop_p : a.Coprime p := Nat.Coprime.coprime_dvd_right ⟨n', rfl⟩ hcop
      have hcop_n' : a.Coprime n' := Nat.Coprime.coprime_dvd_right ⟨p, Nat.mul_comm p n'⟩ hcop
      have ha_nd : a % p ≠ 0 := by
        intro h0
        have hg : p ∣ Nat.gcd a p := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl p)
        rw [hcop_p] at hg; have := Nat.le_of_dvd (by decide) hg; omega
      have hlp : legendreInit a p = 1 ∨ legendreInit a p = -1 := by
        unfold legendreInit; simp only [ha_nd, ↓reduceIte]
        cases isPosQRBool p (a % p) <;> simp
      have hjn := ih n' hn'_lt hn'_odd hcop_n'
      rw [hn', jacobiInit_mul_prime a p n' hp_prime (by omega)]
      rcases hlp with h1 | h1 <;> rcases hjn with h2 | h2 <;> rw [h1, h2] <;> decide

theorem jacobiInit_mul_self_eq_one (a n : Nat) (hn_odd : n % 2 = 1) (hcop : a.Coprime n) :
    jacobiInit a n * jacobiInit a n = 1 := by
  rcases jacobiInit_val_pm1 a n hn_odd hcop with h | h <;> rw [h] <;> decide

theorem jacobiInit_sq_right_eq_one (a k : Nat) (hk_odd : k % 2 = 1) (hcop : a.Coprime k) :
    jacobiInit a (k * k) = 1 := by
  rw [jacobiInit_mul_right a k k (by omega) (by omega)]
  exact jacobiInit_mul_self_eq_one a k hk_odd hcop

theorem nat_split_two_pow (m : Nat) (hm : 0 < m) :
    ∃ e b : Nat, b % 2 = 1 ∧ m = 2 ^ e * b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · exact ⟨0, m, hodd, by simp⟩
    · have hm2_pos : 0 < m / 2 := by omega
      have hm2_lt : m / 2 < m := by omega
      rcases ih (m / 2) hm2_lt hm2_pos with ⟨e, b, hb_odd, hmb⟩
      refine ⟨e + 1, b, hb_odd, ?_⟩
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq, hmb, Nat.pow_succ]; ac_rfl

theorem jacobiInit_two_pow_one (e s : Nat) (hs_odd : s % 2 = 1)
    (h : e = 0 ∨ jacobiInit 2 s = 1) : jacobiInit (2 ^ e) s = 1 := by
  induction e with
  | zero => exact jacobiInit_one_left s hs_odd
  | succ e' ih =>
    rcases h with h0 | h2
    · omega
    · rw [Nat.pow_succ, jacobiInit_mul_left (2 ^ e') 2 s hs_odd, ih (Or.inr h2), h2]; decide

theorem jacobiInit_two_pow_eq (e s n : Nat) (hs_odd : s % 2 = 1) (hn_odd : n % 2 = 1)
    (h : e = 0 ∨ jacobiInit 2 s = jacobiInit 2 n) :
    jacobiInit (2 ^ e) s = jacobiInit (2 ^ e) n := by
  induction e with
  | zero => rw [Nat.pow_zero, jacobiInit_one_left s hs_odd, jacobiInit_one_left n hn_odd]
  | succ e' ih =>
    rcases h with h0 | h2
    · omega
    · rw [Nat.pow_succ, jacobiInit_mul_left (2 ^ e') 2 s hs_odd,
          jacobiInit_mul_left (2 ^ e') 2 n hn_odd, ih (Or.inr h2), h2]

theorem jacobiInit_au_of_4au_dvd_s_add_one (m s : Nat) (hm : 0 < m)
    (hdvd : 4 * m ∣ s + 1) :
    s % 4 = 3 ∧ s.Coprime m ∧ jacobiInit m s = 1 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    cases k with | zero => simp at hk | succ k' => exact Nat.zero_lt_succ k'
  have hs4 : s % 4 = 3 := by
    have : 4 * (m * k) = s + 1 := by rw [← Nat.mul_assoc]; exact hk.symm
    omega
  have hs_odd : s % 2 = 1 := by omega
  have hcop_sm : s.Coprime m := by
    have h1 : (4 * m) ∣ s + 1 := ⟨k, hk⟩
    have hm_dvd : m ∣ 1 * s + 1 := by
      rw [Nat.one_mul]; exact Nat.dvd_trans ⟨4, Nat.mul_comm 4 m⟩ h1
    have hc : m.Coprime s := coprime_of_dvd_mul_add (Nat.coprime_one_right s) hm_dvd
    exact hc.symm
  rcases nat_split_two_pow m hm with ⟨e, b, hb_odd, hme⟩
  have h2_eq : jacobiInit (2 ^ e) s = 1 := by
    apply jacobiInit_two_pow_one e s hs_odd
    cases e with
    | zero => exact Or.inl rfl
    | succ e' =>
      right
      have h8_dvd : 8 ∣ s + 1 := by
        refine ⟨2 ^ e' * b * k, ?_⟩
        rw [hk, hme, Nat.pow_succ]
        have h42 : 4 * (2 ^ e' * 2 * b) * k = (4 * 2) * (2 ^ e' * b * k) := by ac_rfl
        exact h42
      rcases h8_dvd with ⟨t, ht⟩
      have hs8 : s % 8 = 7 := by omega
      rw [jacobiInit_two s hs_odd]; simp [hs8]
  have hb_dvd : b ∣ s + 1 := by
    refine ⟨4 * 2 ^ e * k, ?_⟩
    rw [hk, hme]; ac_rfl
  have hcop_bs : b.Coprime s := by
    have : m = 2 ^ e * b := hme
    rw [this] at hcop_sm
    exact (Nat.Coprime.coprime_dvd_right ⟨2 ^ e, Nat.mul_comm (2 ^ e) b⟩ hcop_sm).symm
  have hsb : jacobiInit s b = if b % 4 = 1 then 1 else -1 := by
    have hneg := jacobiInit_neg_mod s 1 b hb_odd hb_dvd
    rw [jacobiInit_one_left b hb_odd, Int.mul_one] at hneg
    exact hneg
  have hbs : jacobiInit b s = 1 := by
    by_cases hb4 : b % 4 = 1
    · rw [jacobiInit_eq_of_mod4_one b s hb_odd hs_odd hcop_bs (Or.inl hb4), hsb]; simp [hb4]
    · have hb43 : b % 4 = 3 := by omega
      rw [jacobiInit_eq_neg_of_mod4_three b s hb43 hs4 hcop_bs, hsb]; simp [hb4]
  refine ⟨hs4, hcop_sm, ?_⟩
  rw [hme, jacobiInit_mul_left (2 ^ e) b s hs_odd, h2_eq, hbs]; decide

theorem jacobiInit_au_eq_of_4au_dvd_n_add_s (n m s : Nat) (hn4 : n % 4 = 1) (hm : 0 < m)
    (hcop_nm : n.Coprime m) (hdvd : 4 * m ∣ n + s) :
    s % 4 = 3 ∧ s.Coprime m ∧ jacobiInit m s = jacobiInit m n := by
  have hn_odd : n % 2 = 1 := by omega
  rcases hdvd with ⟨k, hk⟩
  have hs4 : s % 4 = 3 := by
    have : 4 * (m * k) = n + s := by rw [← Nat.mul_assoc]; exact hk.symm
    omega
  have hs_odd : s % 2 = 1 := by omega
  have hcop_sm : s.Coprime m := by
    have hg_s : Nat.gcd s m ∣ s := Nat.gcd_dvd_left s m
    have hg_m : Nat.gcd s m ∣ m := Nat.gcd_dvd_right s m
    have hg_ns : Nat.gcd s m ∣ n + s := Nat.dvd_trans hg_m ⟨4 * k, by rw [hk]; ac_rfl⟩
    have hg_n : Nat.gcd s m ∣ n := dvd_of_dvd_add_left hg_s (by rw [Nat.add_comm]; exact hg_ns)
    have hg_nm : Nat.gcd s m ∣ Nat.gcd n m := Nat.dvd_gcd hg_n hg_m
    rw [hcop_nm] at hg_nm
    exact Nat.eq_one_of_dvd_one hg_nm
  rcases nat_split_two_pow m hm with ⟨e, b, hb_odd, hme⟩
  have h2_eq : jacobiInit (2 ^ e) s = jacobiInit (2 ^ e) n := by
    apply jacobiInit_two_pow_eq e s n hs_odd hn_odd
    cases e with
    | zero => exact Or.inl rfl
    | succ e' =>
      right
      have h8_dvd : 8 ∣ n + s := by
        refine ⟨2 ^ e' * b * k, ?_⟩
        rw [hk, hme, Nat.pow_succ]
        have h42 : 4 * (2 ^ e' * 2 * b) * k = (4 * 2) * (2 ^ e' * b * k) := by ac_rfl
        exact h42
      rcases h8_dvd with ⟨t, ht⟩
      rw [jacobiInit_two s hs_odd, jacobiInit_two n hn_odd]
      have hn8c : n % 8 = 1 ∨ n % 8 = 5 := by omega
      rcases hn8c with hn8 | hn8
      · have hs8 : s % 8 = 7 := by omega
        simp [hn8, hs8]
      · have hs8 : s % 8 = 3 := by omega
        simp [hn8, hs8]
  have hb_dvd : b ∣ s + n := by
    refine ⟨4 * 2 ^ e * k, ?_⟩
    rw [Nat.add_comm s n, hk, hme]; ac_rfl
  have hcop_bn : b.Coprime n := by
    rw [hme] at hcop_nm
    exact (Nat.Coprime.coprime_dvd_right ⟨2 ^ e, Nat.mul_comm (2 ^ e) b⟩ hcop_nm).symm
  have hcop_bs : b.Coprime s := by
    rw [hme] at hcop_sm
    exact (Nat.Coprime.coprime_dvd_right ⟨2 ^ e, Nat.mul_comm (2 ^ e) b⟩ hcop_sm).symm
  have hsb : jacobiInit s b = (if b % 4 = 1 then 1 else -1) * jacobiInit n b :=
    jacobiInit_neg_mod s n b hb_odd hb_dvd
  have hbs : jacobiInit b s = jacobiInit b n := by
    rw [jacobiInit_eq_of_mod4_one b n hb_odd hn_odd hcop_bn (Or.inr hn4)]
    by_cases hb4 : b % 4 = 1
    · rw [jacobiInit_eq_of_mod4_one b s hb_odd hs_odd hcop_bs (Or.inl hb4), hsb]; simp [hb4]
    · have hb43 : b % 4 = 3 := by omega
      rw [jacobiInit_eq_neg_of_mod4_three b s hb43 hs4 hcop_bs, hsb]; simp [hb4]
  refine ⟨hs4, hcop_sm, ?_⟩
  rw [hme, jacobiInit_mul_left (2 ^ e) b s hs_odd, jacobiInit_mul_left (2 ^ e) b n hn_odd, h2_eq, hbs]

/-- Theorem 26 (Pure-`Init` Type II Two-Divisor Equivalence — ZERO Mathlib!):
    For any positive `x, c` with `c.Coprime x`,
    `(∃ d > 0, d ∣ x^2 ∧ c ∣ d + x) ↔ (∃ d1 d2 > 0, d1 ∣ x ∧ d2 ∣ x ∧ c ∣ d1 + d2)`. -/
theorem typeII_two_divisors_iff_sq_witness_init (x c : Nat) (hx : 0 < x) (_hc : 0 < c)
    (hcop : c.Coprime x) :
    (∃ d : Nat, 0 < d ∧ d ∣ x * x ∧ (d + x) % c = 0) ↔
    (∃ d1 d2 : Nat, 0 < d1 ∧ 0 < d2 ∧ d1 ∣ x ∧ d2 ∣ x ∧ (d1 + d2) % c = 0) := by
  constructor
  · rintro ⟨d, hd0, hdx2, hmod⟩
    let g := Nat.gcd d x
    have hg_d : g ∣ d := Nat.gcd_dvd_left d x
    have hg_x : g ∣ x := Nat.gcd_dvd_right d x
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left x hd0
    rcases hg_d with ⟨d1, hd1_eq⟩
    rcases hg_x with ⟨d2, hd2_eq⟩
    have hd1_pos : 0 < d1 := by cases d1 with | zero => simp at hd1_eq; omega | succ k => exact Nat.zero_lt_succ k
    have hd2_pos : 0 < d2 := by cases d2 with | zero => simp at hd2_eq; omega | succ k => exact Nat.zero_lt_succ k
    have hcop_12 : d1.Coprime d2 := by
      have hk1 : Nat.gcd d1 d2 ∣ d1 := Nat.gcd_dvd_left d1 d2
      have hk2 : Nat.gcd d1 d2 ∣ d2 := Nat.gcd_dvd_right d1 d2
      have hgk_d : g * Nat.gcd d1 d2 ∣ d := by
        rcases hk1 with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        calc d = g * d1 := hd1_eq
          _ = g * (Nat.gcd d1 d2 * r) := congrArg (g * ·) hr
          _ = g * Nat.gcd d1 d2 * r := (Nat.mul_assoc g (Nat.gcd d1 d2) r).symm
      have hgk_x : g * Nat.gcd d1 d2 ∣ x := by
        rcases hk2 with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        calc x = g * d2 := hd2_eq
          _ = g * (Nat.gcd d1 d2 * r) := congrArg (g * ·) hr
          _ = g * Nat.gcd d1 d2 * r := (Nat.mul_assoc g (Nat.gcd d1 d2) r).symm
      have hgk_g : g * Nat.gcd d1 d2 ∣ g := Nat.dvd_gcd hgk_d hgk_x
      have hle : g * Nat.gcd d1 d2 ≤ g := Nat.le_of_dvd hg0 hgk_g
      have hgcd_pos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1_pos
      by_cases h1 : Nat.gcd d1 d2 = 1
      · exact h1
      · have hge2 : 2 ≤ Nat.gcd d1 d2 := by omega
        have := Nat.mul_le_mul_left g hge2; omega
    have hd1_dvd_d2x : d1 ∣ d2 * x := by
      rcases hdx2 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hg0
      have hl : g * (d2 * x) = x * x := by rw [← Nat.mul_assoc, ← hd2_eq]
      have hr : g * (d1 * m) = d * m := by rw [hd1_eq, Nat.mul_assoc]
      rw [hl, hr, hm]
    have hd1_dvd_x : d1 ∣ x := Nat.Coprime.dvd_of_dvd_mul_left hcop_12 hd1_dvd_d2x
    have hd2_dvd_x : d2 ∣ x := ⟨g, by rw [hd2_eq, Nat.mul_comm]⟩
    have hc_cop_g : c.Coprime g := Nat.Coprime.coprime_dvd_right ⟨d2, hd2_eq⟩ hcop
    have hc_dvd_sum : c ∣ g * (d1 + d2) := by
      rw [Nat.mul_add, ← hd1_eq, ← hd2_eq]; exact Nat.dvd_of_mod_eq_zero hmod
    have hc_dvd_12 : c ∣ d1 + d2 := Nat.Coprime.dvd_of_dvd_mul_left hc_cop_g hc_dvd_sum
    exact ⟨d1, d2, hd1_pos, hd2_pos, hd1_dvd_x, hd2_dvd_x, Nat.mod_eq_zero_of_dvd hc_dvd_12⟩
  · rintro ⟨d1, d2, hd1_pos, hd2_pos, hd1x, ⟨q, hq⟩, hmod⟩
    have hq_pos : 0 < q := by cases q with | zero => simp at hq; omega | succ k => exact Nat.zero_lt_succ k
    refine ⟨d1 * q, Nat.mul_pos hd1_pos hq_pos, ?_, ?_⟩
    · rcases hd1x with ⟨r, hr⟩
      refine ⟨r * d2, ?_⟩
      calc x * x = (d1 * r) * (d2 * q) := by rw [← hr, ← hq]
        _ = (d1 * q) * (r * d2) := by ac_rfl
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨m, hm⟩
      apply Nat.mod_eq_zero_of_dvd
      refine ⟨m * q, ?_⟩
      calc d1 * q + x = d1 * q + d2 * q := by rw [hq]
        _ = (d1 + d2) * q := by rw [← Nat.add_mul]
        _ = (c * m) * q := by rw [hm]
        _ = c * (m * q) := by ac_rfl

/-- Theorem 27a (Pure-`Init` Type II Sign Law — ZERO Mathlib, arbitrary odd `n ≡ 1 (mod 4)`):
    If `n % 4 = 1`, `a > 0`, `u > 0`, `n.Coprime (a * u)`, `s ∣ a * n + u`, and `4 * a * u ∣ s + 1`,
    then `jacobiInit s n = -1`! -/
theorem typeII_sign_init (n a u s : Nat) (hn4 : n % 4 = 1) (ha : 0 < a) (hu : 0 < u)
    (hcop : n.Coprime (a * u)) (hs_dvd : s ∣ a * n + u) (h4au : 4 * a * u ∣ s + 1) :
    jacobiInit s n = -1 := by
  have hn_odd : n % 2 = 1 := by omega
  have h4m : 4 * (a * u) ∣ s + 1 := by rw [← Nat.mul_assoc]; exact h4au
  rcases jacobiInit_au_of_4au_dvd_s_add_one (a * u) s (Nat.mul_pos ha hu) h4m with ⟨hs4, hcop_sau, hj_au_s⟩
  have hs_odd : s % 2 = 1 := by omega
  have hcop_nu : n.Coprime u := Nat.Coprime.coprime_dvd_right ⟨a, Nat.mul_comm a u⟩ hcop
  have hcop_sn : s.Coprime n := coprime_of_dvd_mul_add hcop_nu hs_dvd
  have hcop_as : a.Coprime s := (Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ hcop_sau).symm
  rw [jacobiInit_eq_of_mod4_one s n hs_odd hn_odd hcop_sn (Or.inr hn4)]
  have hneg := jacobiInit_neg_mod (a * n) u s hs_odd hs_dvd
  rw [jacobiInit_mul_left a n s hs_odd] at hneg
  have hs4ne : ¬ (s % 4 = 1) := by omega
  simp only [hs4ne, ↓reduceIte] at hneg
  have hmul : jacobiInit a s * (jacobiInit a s * jacobiInit n s) = jacobiInit a s * (-1 * jacobiInit u s) :=
    congrArg (fun z => jacobiInit a s * z) hneg
  rw [← Int.mul_assoc, jacobiInit_mul_self_eq_one a s hs_odd hcop_as, Int.one_mul] at hmul
  have hr : jacobiInit a s * (-1 * jacobiInit u s) = -1 * (jacobiInit a s * jacobiInit u s) := by
    rw [← Int.mul_assoc, Int.mul_comm (jacobiInit a s) (-1), Int.mul_assoc]
  rw [hr, ← jacobiInit_mul_left a u s hs_odd, hj_au_s] at hmul
  exact hmul

/-- Theorem 27b (SHARPENED Pure-`Init` Type I Sign Law — resolves Part 2 `>>48` §4 with ZERO `n % 8 = 1`
    and ZERO `gcd(a, u) = 1` hypotheses, ZERO Mathlib!):
    If `n % 4 = 1`, `a > 0`, `u > 0`, `n.Coprime (a * u)`, `s ∣ u * n + a`, and `4 * a * u ∣ n + s`,
    then `jacobiInit s n = -jacobiInit (a * u) n`! -/
theorem typeI_sign_sharpened_init (n a u s : Nat) (hn4 : n % 4 = 1) (ha : 0 < a) (hu : 0 < u)
    (hcop : n.Coprime (a * u)) (hs_dvd : s ∣ u * n + a) (h4au : 4 * a * u ∣ n + s) :
    jacobiInit s n = -jacobiInit (a * u) n := by
  have hn_odd : n % 2 = 1 := by omega
  have h4m : 4 * (a * u) ∣ n + s := by rw [← Nat.mul_assoc]; exact h4au
  rcases jacobiInit_au_eq_of_4au_dvd_n_add_s n (a * u) s hn4 (Nat.mul_pos ha hu) hcop h4m with
    ⟨hs4, hcop_sau, hj_au_eq⟩
  have hs_odd : s % 2 = 1 := by omega
  have hcop_na : n.Coprime a := Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ hcop
  have hcop_sn : s.Coprime n := coprime_of_dvd_mul_add hcop_na hs_dvd
  have hcop_us : u.Coprime s := (Nat.Coprime.coprime_dvd_right ⟨a, Nat.mul_comm a u⟩ hcop_sau).symm
  rw [jacobiInit_eq_of_mod4_one s n hs_odd hn_odd hcop_sn (Or.inr hn4)]
  have hneg := jacobiInit_neg_mod (u * n) a s hs_odd hs_dvd
  rw [jacobiInit_mul_left u n s hs_odd] at hneg
  have hs4ne : ¬ (s % 4 = 1) := by omega
  simp only [hs4ne, ↓reduceIte] at hneg
  have hmul : jacobiInit u s * (jacobiInit u s * jacobiInit n s) = jacobiInit u s * (-1 * jacobiInit a s) :=
    congrArg (fun z => jacobiInit u s * z) hneg
  rw [← Int.mul_assoc, jacobiInit_mul_self_eq_one u s hs_odd hcop_us, Int.one_mul] at hmul
  have hr : jacobiInit u s * (-1 * jacobiInit a s) = -(jacobiInit a s * jacobiInit u s) := by
    rw [← Int.mul_assoc, Int.mul_comm (jacobiInit u s) (-1), Int.mul_assoc,
        Int.mul_comm (jacobiInit u s) (jacobiInit a s), Int.neg_mul, Int.one_mul]
  rw [hr, ← jacobiInit_mul_left a u s hs_odd, hj_au_eq] at hmul
  exact hmul

/-- Theorem 27c (Universal Odd-Square Impossibility for BOTH Type II and Type I Coprime Budget Witnesses —
    generalizes `>>48`'s `prime_square_no_budget_witness` to ALL odd squares `k^2` in Pure `Init`!):
    For EVERY odd integer `k` (prime OR composite!) and EVERY `(a, u)` with `k.Coprime (a * u)`:
    - NO Type II witness (`s ∣ a*k^2 + u ∧ 4*a*u ∣ s + 1`) exists;
    - NO Type I witness (`s ∣ u*k^2 + a ∧ 4*a*u ∣ k^2 + s`) exists! -/
theorem odd_square_no_typeII_or_typeI_coprime_witness_init (k a u : Nat)
    (hk_odd : k % 2 = 1) (ha : 0 < a) (hu : 0 < u) (hcop : k.Coprime (a * u)) :
    (∀ s : Nat, ¬ (s ∣ a * (k * k) + u ∧ 4 * a * u ∣ s + 1)) ∧
    (∀ s : Nat, ¬ (s ∣ u * (k * k) + a ∧ 4 * a * u ∣ k * k + s)) := by
  have hk2_4 : (k * k) % 4 = 1 := by
    have hk4c : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rw [Nat.mul_mod]; rcases hk4c with h | h <;> rw [h] <;> decide
  have hcop2 : (k * k).Coprime (a * u) := Nat.Coprime.mul_left hcop hcop
  refine ⟨?_, ?_⟩
  · intro s ⟨hs_dvd, h4au⟩
    have hsign := typeII_sign_init (k * k) a u s hk2_4 ha hu hcop2 hs_dvd h4au
    have hcop_ku : k.Coprime u := Nat.Coprime.coprime_dvd_right ⟨a, Nat.mul_comm a u⟩ hcop
    have hcop_sk : s.Coprime k := coprime_of_dvd_mul_add hcop_ku (by
      have : a * (k * k) + u = (a * k) * k + u := by ac_rfl
      rw [← this]; exact hs_dvd)
    have hsq := jacobiInit_sq_right_eq_one s k hk_odd hcop_sk
    rw [hsq] at hsign; omega
  · intro s ⟨hs_dvd, h4au⟩
    have hsign := typeI_sign_sharpened_init (k * k) a u s hk2_4 ha hu hcop2 hs_dvd h4au
    have hcop_ka : k.Coprime a := Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ hcop
    have hcop_sk : s.Coprime k := coprime_of_dvd_mul_add hcop_ka (by
      have : u * (k * k) + a = (u * k) * k + a := by ac_rfl
      rw [← this]; exact hs_dvd)
    have hsq_s := jacobiInit_sq_right_eq_one s k hk_odd hcop_sk
    have hsq_au := jacobiInit_sq_right_eq_one (a * u) k hk_odd hcop.symm
    rw [hsq_s, hsq_au] at hsign; omega

/-- Theorem 28a (First Lean 4 Formalization of the Column Sign Law from Part 2 `>>45` §4, Pure `Init`!):
    For EVERY odd `n ≡ 1 (mod 4)`, `a, u > 0` with `n.Coprime (a * u)`, odd `d`, column `t` with
    `d ∣ a * t + u`, and factor `f` passing column `t` (`f ∣ a * n + u` and `4 * a * u ∣ d * f + 1`):
    `jacobiInit f n = -jacobiInit t d`! -/
theorem column_sign_law_init (n a u d f t : Nat) (hn4 : n % 4 = 1) (ha : 0 < a) (hu : 0 < u)
    (hcop : n.Coprime (a * u)) (hd_odd : d % 2 = 1)
    (hf_dvd : f ∣ a * n + u) (h4au : 4 * a * u ∣ d * f + 1) (hcol : d ∣ a * t + u) :
    jacobiInit f n = -jacobiInit t d := by
  have hn_odd : n % 2 = 1 := by omega
  have h4m : 4 * (a * u) ∣ d * f + 1 := by rw [← Nat.mul_assoc]; exact h4au
  rcases jacobiInit_au_of_4au_dvd_s_add_one (a * u) (d * f) (Nat.mul_pos ha hu) h4m with
    ⟨hdf4, hcop_df_au, hj_au_df⟩
  have hf_odd : f % 2 = 1 := by
    by_cases h2 : f % 2 = 0
    · have : (d * f) % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
      omega
    · omega
  have hd_pos : 0 < d := by omega
  have hf_pos : 0 < f := by omega
  have hcop_nu : n.Coprime u := Nat.Coprime.coprime_dvd_right ⟨a, Nat.mul_comm a u⟩ hcop
  have hcop_fn : f.Coprime n := coprime_of_dvd_mul_add hcop_nu hf_dvd
  have hcop_dau : d.Coprime (a * u) := Nat.Coprime.coprime_dvd_left ⟨f, rfl⟩ hcop_df_au
  have hcop_fau : f.Coprime (a * u) := Nat.Coprime.coprime_dvd_left ⟨d, Nat.mul_comm d f⟩ hcop_df_au
  have hcop_af : a.Coprime f := (Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ hcop_fau).symm
  have hcop_ad : a.Coprime d := (Nat.Coprime.coprime_dvd_right ⟨u, rfl⟩ hcop_dau).symm
  -- Step 1: `(f / n) = (n / f) = (if f % 4 = 1 then 1 else -1) * (a * u / f)`
  have hfn : jacobiInit f n = (if f % 4 = 1 then 1 else -1) * jacobiInit (a * u) f := by
    rw [jacobiInit_eq_of_mod4_one f n hf_odd hn_odd hcop_fn (Or.inr hn4)]
    have hneg := jacobiInit_neg_mod (a * n) u f hf_odd hf_dvd
    rw [jacobiInit_mul_left a n f hf_odd] at hneg
    have hmul : jacobiInit a f * (jacobiInit a f * jacobiInit n f) =
        jacobiInit a f * ((if f % 4 = 1 then 1 else -1) * jacobiInit u f) :=
      congrArg (fun z => jacobiInit a f * z) hneg
    rw [← Int.mul_assoc, jacobiInit_mul_self_eq_one a f hf_odd hcop_af, Int.one_mul] at hmul
    have hr : jacobiInit a f * ((if f % 4 = 1 then 1 else -1) * jacobiInit u f) =
        (if f % 4 = 1 then 1 else -1) * (jacobiInit a f * jacobiInit u f) := by
      rw [← Int.mul_assoc, Int.mul_comm (jacobiInit a f) _, Int.mul_assoc]
    rw [hr, ← jacobiInit_mul_left a u f hf_odd] at hmul
    exact hmul
  -- Step 2: `(a * u / d) * (a * u / f) = (a * u / df) = 1`, hence `(a * u / f) = (a * u / d)`
  have hj_eq : jacobiInit (a * u) f = jacobiInit (a * u) d := by
    rw [jacobiInit_mul_right (a * u) d f hd_pos hf_pos] at hj_au_df
    rcases jacobiInit_val_pm1 (a * u) d hd_odd hcop_dau.symm with h | h <;> rw [h] at hj_au_df ⊢ <;> omega
  -- Step 3: from `d ∣ a * t + u`, `(a * u / d) = (if d % 4 = 1 then 1 else -1) * (t / d)`
  have htd : jacobiInit (a * u) d = (if d % 4 = 1 then 1 else -1) * jacobiInit t d := by
    have hneg := jacobiInit_neg_mod u (a * t) d hd_odd (by rw [Nat.add_comm]; exact hcol)
    rw [jacobiInit_mul_left a t d hd_odd] at hneg
    rw [jacobiInit_mul_left a u d hd_odd, hneg]
    have hl : jacobiInit a d * ((if d % 4 = 1 then 1 else -1) * (jacobiInit a d * jacobiInit t d)) =
        (if d % 4 = 1 then 1 else -1) * ((jacobiInit a d * jacobiInit a d) * jacobiInit t d) := by
      rw [← Int.mul_assoc, Int.mul_comm (jacobiInit a d) _, Int.mul_assoc, ← Int.mul_assoc (jacobiInit a d)]
    rw [hl, jacobiInit_mul_self_eq_one a d hd_odd hcop_ad, Int.one_mul]
  -- Step 4: `(d * f) % 4 = 3` forces opposite signs of `f % 4` and `d % 4`!
  rw [hfn, hj_eq, htd]
  have hd4c : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hf4c : f % 4 = 1 ∨ f % 4 = 3 := by omega
  have hmod4 : (d * f) % 4 = (d % 4 * (f % 4)) % 4 := Nat.mul_mod d f 4
  rcases hd4c with hd4 | hd4 <;> rcases hf4c with hf4 | hf4
  · rw [hd4, hf4] at hmod4; omega
  · simp [hd4, hf4]
  · simp [hd4, hf4]
  · rw [hd4, hf4] at hmod4; omega

/-- Theorem 28b (`K_d` Odd-Square Total-Emptiness — Pure `Init`!):
    For EVERY odd square `n = k^2` (prime OR composite `k`), EVERY `(a, u)` with `k.Coprime (a * u)`,
    EVERY odd `d`, and EVERY column `t` satisfying `d ∣ a * t + u` and `jacobiInit t d = 1`
    (which includes ALL `t ∈ K_d(k^2)` whenever `gcd(d, k) = 1`!):
    NO factor `f` can pass column `t` (`¬ (f ∣ a * k^2 + u ∧ 4 * a * u ∣ d * f + 1)`) at ANY budget! -/
theorem Kd_empty_for_odd_square_init (k a u d t f : Nat)
    (hk_odd : k % 2 = 1) (ha : 0 < a) (hu : 0 < u) (hcop : k.Coprime (a * u))
    (hd_odd : d % 2 = 1) (hcol : d ∣ a * t + u) (hKd : jacobiInit t d = 1) :
    ¬ (f ∣ a * (k * k) + u ∧ 4 * a * u ∣ d * f + 1) := by
  rintro ⟨hf_dvd, h4au⟩
  have hk2_4 : (k * k) % 4 = 1 := by
    have hk4c : k % 4 = 1 ∨ k % 4 = 3 := by omega
    rw [Nat.mul_mod]; rcases hk4c with h | h <;> rw [h] <;> decide
  have hcop2 : (k * k).Coprime (a * u) := Nat.Coprime.mul_left hcop hcop
  have hlaw := column_sign_law_init (k * k) a u d f t hk2_4 ha hu hcop2 hd_odd hf_dvd h4au hcol
  rw [hKd] at hlaw
  have hcop_ku : k.Coprime u := Nat.Coprime.coprime_dvd_right ⟨a, Nat.mul_comm a u⟩ hcop
  have hcop_fk : f.Coprime k := coprime_of_dvd_mul_add hcop_ku (by
    have : a * (k * k) + u = (a * k) * k + u := by ac_rfl
    rw [← this]; exact hf_dvd)
  have hsq := jacobiInit_sq_right_eq_one f k hk_odd hcop_fk
  rw [hsq] at hlaw; omega


/-! ### Section 7: Exact Depth-2 Saturation of `F^+_{\le 2}(ell)` & Unconditional Closed-Set
    Harmonic-Weight Lower Bound on `G_p` (ZERO GRH, Pure `Init`!) -/

/-- Theorem 29a (Exact 4-Character Translation for Depth-2 Auxiliary Prime `q ≡ 3 (mod 4)`):
    For odd primes `ell, q, r` with `q % 4 = 3`, `q ≠ ell`, `q ≠ 3`, `q ≠ r`:
    (1) `¬ IsQR q (q - (sigma4 ell * ell) % q) ↔ jacobiInit (sigma4 ell * ell) q = 1`
        (which equals `-(q / ell)` if `ell % 4 = 3`, and `-(q / 3)*(q / ell)` if `ell % 4 = 1`!),
    (2) `¬ IsQR r (r - q % r) ↔ legendreInit r q = -1` (universally for BOTH `r % 4 = 1` and `r % 4 = 3`!). -/
theorem two_hop_aux_char_iff_init (ell q r : Nat)
    (hell : IsPrime ell) (hq : IsPrime q) (hr : IsPrime r)
    (hell3 : 3 ≤ ell) (hq4 : q % 4 = 3) (hr3 : 3 ≤ r)
    (hq_ne_ell : q ≠ ell) (hq_ne_3 : q ≠ 3) (hq_ne_r : q ≠ r) :
    (0 < (sigma4 ell * ell) % q ∧
     (¬ IsQR q (q - (sigma4 ell * ell) % q) ↔ jacobiInit (sigma4 ell * ell) q = 1)) ∧
    (0 < q % r ∧
     (¬ IsQR r (r - q % r) ↔ legendreInit r q = -1)) := by
  have hq3 : 3 ≤ q := by omega
  have hq_odd : q % 2 = 1 := by omega
  have hr_odd : r % 2 = 1 := by
    by_cases h2 : r % 2 = 0
    · rcases hr.2 2 ⟨r / 2, by omega⟩ with h | h <;> omega
    · omega
  have hAq_nd : (sigma4 ell * ell) % q ≠ 0 := by
    intro h0
    rcases prime_dvd_mul hq (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · unfold sigma4 at h1; split at h1
      · have := Nat.le_of_dvd (by decide) h1; omega
      · have := Nat.le_of_dvd (by decide) h1; omega
    · rcases hell.2 q h2 with h | h <;> omega
  have hqr_nd : q % r ≠ 0 := by
    intro h0; rcases hq.2 r (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hrq_nd : r % q ≠ 0 := by
    intro h0; rcases hr.2 q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · -- Part 1: `¬ IsQR q (q - A % q) ↔ jacobiInit A q = 1`
    let A := sigma4 ell * ell
    have hA_pos : 0 < A % q := by dsimp only [A]; omega
    have hA_lt : A % q < q := Nat.mod_lt A (by omega)
    have hneg_nd : (q - A % q) % q ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : q - A % q < q)]; omega
    rw [← legendreInit_eq_neg_one_iff (q - A % q) q hq hneg_nd, ← jacobiInit_prime _ q hq]
    have hdvd : q ∣ (q - A % q) + (A % q) := ⟨1, by omega⟩
    have hneg := jacobiInit_neg_mod (q - A % q) (A % q) q hq_odd hdvd
    have hq4ne : ¬ (q % 4 = 1) := by omega
    simp only [hq4ne, ↓reduceIte] at hneg
    rw [hneg, jacobiInit_mod (A % q) A q (Nat.mod_mod A q)]
    dsimp only [A]
    constructor <;> intro h <;> omega
  · -- Part 2: `¬ IsQR r (r - q % r) ↔ legendreInit r q = -1`
    have hq_lt : q % r < r := Nat.mod_lt q (by omega)
    have hneg_nd : (r - q % r) % r ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega : r - q % r < r)]; omega
    rw [← legendreInit_eq_neg_one_iff (r - q % r) r hr hneg_nd, ← jacobiInit_prime _ r hr]
    have hdvd : r ∣ (r - q % r) + (q % r) := ⟨1, by omega⟩
    have hneg := jacobiInit_neg_mod (r - q % r) (q % r) r hr_odd hdvd
    rw [hneg, jacobiInit_mod (q % r) q r (Nat.mod_mod q r), jacobiInit_prime q r hr]
    have hrec := legendreInit_reciprocity q r hq hr hq3 hr3 hq_ne_r
    have hr4c : r % 4 = 1 ∨ r % 4 = 3 := by omega
    have hcop_rq : r.Coprime q := by
      rw [Nat.coprime_comm]
      by_cases h1 : Nat.gcd q r = 1
      · exact h1
      · rcases hq.2 (Nat.gcd q r) (Nat.gcd_dvd_left q r) with h | h
        · exact absurd h h1
        · have : q ∣ r := by rw [← h]; exact Nat.gcd_dvd_right q r
          rcases hr.2 q this with h' | h' <;> omega
    have hrq_pm : legendreInit r q = 1 ∨ legendreInit r q = -1 := by
      rw [← jacobiInit_prime r q hq]; exact jacobiInit_val_pm1 r q hq_odd hcop_rq
    have hqr_pm : legendreInit q r = 1 ∨ legendreInit q r = -1 := by
      rw [← jacobiInit_prime q r hr]; exact jacobiInit_val_pm1 q r hr_odd hcop_rq.symm
    rcases hr4c with hr4 | hr4 <;> rcases hrq_pm with h1 | h1 <;> rcases hqr_pm with h2 | h2 <;>
      (simp [hq4, hr4, h1, h2] at hrec ⊢)

/-- Theorem 29b (Deterministic Depth-2 Saturation Theorem for `F^+_{\le 2}(ell)` in Pure `Init`!):
    For any prime `p % 4 = 1`, source vertex `ell`, target QNR prime `r < p`, and ANY auxiliary QNR prime
    `q < p` with `q % 4 = 3`, `q ≠ ell`, `q ≠ 3`, `q ≠ r`, `jacobiInit (sigma4 ell * ell) q = 1`,
    `legendreInit r q = -1`, `sigma4 ell * ell * (q - 2)^2 < 3 * p`, and `q * (r - 2)^2 < 3 * p`:
    EVERY Type II (resp. two-branch) all-failing closed set `C` containing `ell` MUST contain BOTH `q` AND `r`! -/
theorem two_hop_saturation_Fplus_init (p ell q r : Nat)
    (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hell : IsPrime ell) (hell3 : 3 ≤ ell)
    (hq : IsPrime q) (hq4 : q % 4 = 3) (hq_lt : q < p) (hq_nqr : ¬ IsQR p q)
    (hr : IsPrime r) (hr3 : 3 ≤ r) (hr_lt : r < p) (hr_nqr : ¬ IsQR p r)
    (hq_ne_ell : q ≠ ell) (hq_ne_3 : q ≠ 3) (hq_ne_r : q ≠ r)
    (hchar1 : jacobiInit (sigma4 ell * ell) q = 1)
    (hchar2 : legendreInit r q = -1)
    (hb1 : sigma4 ell * ell * (q - 2) * (q - 2) < 3 * p)
    (hb2 : q * (r - 2) * (r - 2) < 3 * p) :
    (∀ C : Nat → Prop, C ell →
      (∀ v t, C v → IsGpSource p v t → ¬ GpSourceSuccessTypeII p v t) →
      (∀ v w, C v → IsGpEdgeTypeII p v w → C w) → C q ∧ C r) ∧
    (∀ C : Nat → Prop, C ell →
      (∀ v t, C v → IsGpSource p v t → ¬ GpSourceSuccess p v t) →
      (∀ v w, C v → IsGpEdge p v w → C w) → C q ∧ C r) := by
  have hell_odd : ell % 2 = 1 := by
    by_cases h2 : ell % 2 = 0
    · rcases hell.2 2 ⟨ell / 2, by omega⟩ with h | h <;> omega
    · omega
  have hq3 : 3 ≤ q := by omega
  have hq_odd : q % 2 = 1 := by omega
  have hsig_q : sigma4 q = 1 := by unfold sigma4; simp [hq4]
  rcases two_hop_aux_char_iff_init ell q r hell hq hr hell3 hq4 hr3 hq_ne_ell hq_ne_3 hq_ne_r with
    ⟨⟨hAq_pos, hiff1⟩, ⟨hqr_pos, hiff2⟩⟩
  have hch1 : ¬ IsQR q (q - (sigma4 ell * ell) % q) := hiff1.mpr hchar1
  have hch2 : ¬ IsQR r (r - (sigma4 q * q) % r) := by rw [hsig_q, Nat.one_mul]; exact hiff2.mpr hchar2
  have hAq2_pos : 0 < (sigma4 q * q) % r := by rw [hsig_q, Nat.one_mul]; exact hqr_pos
  have hb2' : sigma4 q * q * (r - 2) * (r - 2) < 3 * p := by rw [hsig_q, Nat.one_mul]; exact hb2
  refine ⟨?_, ?_⟩
  · intro C hCell hfail hclosed
    have he1 : IsGpEdgeTypeII p ell q :=
      (parallax_forced_edge_Tq_plus_2_init p ell q hp hp4 hell_odd hq hq3 hq_lt hq_nqr hAq_pos hch1 hb1).1
        (fun t => hfail ell t hCell)
    have hCq : C q := hclosed ell q hCell he1
    have he2 : IsGpEdgeTypeII p q r :=
      (parallax_forced_edge_Tq_plus_2_init p q r hp hp4 hq_odd hr hr3 hr_lt hr_nqr hAq2_pos hch2 hb2').1
        (fun t => hfail q t hCq)
    exact ⟨hCq, hclosed q r hCq he2⟩
  · intro C hCell hfail hclosed
    have he1 : IsGpEdge p ell q :=
      (parallax_forced_edge_Tq_plus_2_init p ell q hp hp4 hell_odd hq hq3 hq_lt hq_nqr hAq_pos hch1 hb1).2
        (fun t => hfail ell t hCell)
    have hCq : C q := hclosed ell q hCell he1
    have he2 : IsGpEdge p q r :=
      (parallax_forced_edge_Tq_plus_2_init p q r hp hp4 hq_odd hr hr3 hr_lt hr_nqr hAq2_pos hch2 hb2').2
        (fun t => hfail q t hCq)
    exact ⟨hCq, hclosed q r hCq he2⟩

/-- Helper: Any `x > 0` with `legendreInit x p = -1` (for odd prime `p`) has a prime divisor `r ∣ x`
    with `legendreInit r p = -1` (hence `¬ IsQR p r`). -/
theorem exists_prime_dvd_nqr_of_legendre_neg_one (p x : Nat) (hp : IsPrime p) (hp3 : 3 ≤ p)
    (hx0 : 0 < x) (hneg : legendreInit x p = -1) :
    ∃ r : Nat, IsPrime r ∧ r ∣ x ∧ legendreInit r p = -1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx1 : x = 1
    · subst hx1; rw [legendreInit_one p hp] at hneg; omega
    · have hx2 : 2 ≤ x := by omega
      have hspec := minPrimeDiv_spec x hx2
      rcases (⟨minPrimeDiv x, rfl⟩ : ∃ q, minPrimeDiv x = q) with ⟨q, hq_def⟩
      rw [hq_def] at hspec
      rcases hspec with ⟨hq2, _, hqx, hq_prime, _⟩
      rcases hqx with ⟨x', hx'⟩
      have hx'_pos : 0 < x' := by cases x' with | zero => simp at hx'; omega | succ k => exact Nat.zero_lt_succ k
      have hx'_lt : x' < x := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) hx'_pos
        rw [Nat.one_mul] at this; omega
      rw [hx', legendreInit_mul q x' p hp hp3] at hneg
      have hq_cases : legendreInit q p = 0 ∨ legendreInit q p = 1 ∨ legendreInit q p = -1 := by
        unfold legendreInit; split
        · exact Or.inl rfl
        · cases isPosQRBool p (q % p) <;> simp
      rcases hq_cases with h0 | h1 | hneg_q
      · rw [h0, Int.zero_mul] at hneg; omega
      · rw [h1, Int.one_mul] at hneg
        rcases ih x' hx'_lt hx'_pos hneg with ⟨r, hrp, hrx', hrn⟩
        exact ⟨r, hrp, Nat.dvd_trans hrx' ⟨q, by rw [hx', Nat.mul_comm]⟩, hrn⟩
      · exact ⟨q, hq_prime, ⟨x', hx'⟩, hneg_q⟩

/-- Theorem 30a (Unconditional Odd-`t` Child Existence on Hard Primes, Pure `Init`!):
    For any hard prime `p`, failing vertex `q`, and valid odd source `t` (`IsGpSource p q t`),
    there exists an odd QNR prime `r < p` with `IsGpEdgeTypeII p q r`, `0 < (sigma4 q * q) % r`,
    and `(p + sigma4 q * q * t * t) % r = 0`! -/
theorem gp_failing_vertex_odd_t_hit_init (p q t : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (hq : IsGpVertex p q) (hsrc : IsGpSource p q t)
    (hfail : ¬ GpSourceSuccessTypeII p q t) :
    ∃ r : Nat, IsGpEdgeTypeII p q r ∧ 0 < (sigma4 q * q) % r ∧
      (p + sigma4 q * q * t * t) % r = 0 := by
  rcases hard_mod840_local_residues p hh with ⟨hp8, hp3_mod, _, _⟩
  have hp4 : p % 4 = 1 := by omega
  have hp3 : 3 ≤ p := by have := hp.1; omega
  rcases hq with ⟨hq_p, hq3, hq_lt, hq_nqr⟩
  have hq_odd : q % 2 = 1 := by
    by_cases h2 : q % 2 = 0
    · rcases hq_p.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
    · omega
  rcases hsrc with ⟨ht_odd, ht_pos, hc_lt⟩
  let c := sigma4 q * q * t * t
  let x := (p + c) / 4
  have h4x : 4 * x = p + c := by
    have hmod4 := sig_q_mul_t2_mod4 p q t hp4 hq_odd ht_odd
    dsimp only [x, c]; omega
  have hx0 : 0 < x := by omega
  have hx_lt_p : x < p := by omega
  have hleg2 : legendreInit 2 p = 1 := by rw [legendreInit_two p hp hp3]; simp [hp8]
  have hleg4 : legendreInit 4 p = 1 := by
    change legendreInit (2 * 2) p = 1; rw [legendreInit_mul 2 2 p hp hp3, hleg2]; decide
  have hleg3 : legendreInit 3 p = 1 := by
    have hp_gt3 : 3 < p := by omega
    have h3_prime : IsPrime 3 := ⟨by decide, fun d hd => by
      have h1 : d ≤ 3 := Nat.le_of_dvd (by decide) hd
      have h2 : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
      match d with
      | 0 => omega
      | 1 => exact Or.inl rfl
      | 2 => contradiction
      | 3 => exact Or.inr rfl
      | _ + 4 => omega⟩
    have hrec := legendreInit_reciprocity 3 p h3_prime hp (by decide) hp3 (by omega)
    simp only [hp4, or_true, ↓reduceIte] at hrec
    have hp3_leg : legendreInit p 3 = 1 := by
      rw [← legendreInit_mod p 3, hp3_mod]; exact legendreInit_one 3 h3_prime
    rw [hp3_leg, Int.mul_one] at hrec; exact hrec
  have hleg_sig : legendreInit (sigma4 q) p = 1 := by
    unfold sigma4; split
    · exact legendreInit_one p hp
    · exact hleg3
  have hq_nd : q % p ≠ 0 := by rw [Nat.mod_eq_of_lt hq_lt]; omega
  have hleg_q : legendreInit q p = -1 := (legendreInit_eq_neg_one_iff q p hp hq_nd).mpr hq_nqr
  have ht_lt_p : t < p := by
    have hsig1 : 1 ≤ sigma4 q := by unfold sigma4; split <;> decide
    have hsq1 : 3 ≤ sigma4 q * q := by have := Nat.mul_le_mul hsig1 hq3; omega
    have ht_le_t2 : t ≤ t * t := by have := Nat.mul_le_mul_left t ht_pos; rw [Nat.mul_one] at this; exact this
    have : 3 * t ≤ sigma4 q * q * t * t := by
      have h1 : 3 * (t * t) ≤ (sigma4 q * q) * (t * t) := Nat.mul_le_mul_right (t * t) hsq1
      have h2 : (sigma4 q * q) * (t * t) = sigma4 q * q * t * t := by ac_rfl
      omega
    omega
  have ht_nd : t % p ≠ 0 := by rw [Nat.mod_eq_of_lt ht_lt_p]; omega
  have hleg_t2 : legendreInit (t * t) p = 1 := by
    rw [legendreInit_mul t t p hp hp3]
    have hcop_tp : t.Coprime p := by
      by_cases h1 : Nat.gcd t p = 1
      · exact h1
      · rcases hp.2 (Nat.gcd t p) (Nat.gcd_dvd_right t p) with h | h
        · exact absurd h h1
        · have : p ∣ t := by rw [← h]; exact Nat.gcd_dvd_left t p
          have := Nat.le_of_dvd ht_pos this; omega
    rw [← jacobiInit_prime t p hp]
    exact jacobiInit_mul_self_eq_one t p (by omega) hcop_tp
  have hleg_x : legendreInit x p = -1 := by
    have h1 : legendreInit (4 * x) p = legendreInit x p := by
      rw [legendreInit_mul 4 x p hp hp3, hleg4, Int.one_mul]
    rw [← h1, h4x, ← legendreInit_mod (p + c) p, Nat.add_mod_left, legendreInit_mod c p]
    have hc_eq : c = sigma4 q * (q * (t * t)) := by dsimp only [c]; ac_rfl
    rw [hc_eq, legendreInit_mul (sigma4 q) (q * (t * t)) p hp hp3,
        legendreInit_mul q (t * t) p hp hp3, hleg_sig, hleg_q, hleg_t2]; decide
  rcases exists_prime_dvd_nqr_of_legendre_neg_one p x hp hp3 hx0 hleg_x with ⟨r, hr_p, hr_dvd_x, hr_leg⟩
  have hr_le_x : r ≤ x := Nat.le_of_dvd hx0 hr_dvd_x
  have hr_lt_p : r < p := by omega
  have hr_nd : r % p ≠ 0 := by rw [Nat.mod_eq_of_lt hr_lt_p]; have := hr_p.1; omega
  have hr_nqr : ¬ IsQR p r := (legendreInit_eq_neg_one_iff r p hp hr_nd).mp hr_leg
  have hr_dvd_sum : r ∣ p + c := by
    rw [← h4x]; exact Nat.dvd_trans hr_dvd_x ⟨4, Nat.mul_comm 4 x⟩
  have hAq_pos : 0 < (sigma4 q * q) % r := by
    by_cases h0 : (sigma4 q * q) % r = 0
    · have hr_dvd_c : r ∣ c := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) ⟨t * t, by dsimp only [c]; ac_rfl⟩
      have hr_dvd_p : r ∣ p := dvd_of_dvd_add_left hr_dvd_c (by rw [Nat.add_comm]; exact hr_dvd_sum)
      rcases hp.2 r hr_dvd_p with h1 | hpeq
      · have := hr_p.1; omega
      · omega
    · omega
  exact ⟨r, ⟨t, ⟨ht_odd, ht_pos, hc_lt⟩, hfail, hr_p, hr_nqr, hr_dvd_x⟩, hAq_pos,
         Nat.mod_eq_zero_of_dvd hr_dvd_sum⟩

/-- Theorem 30b (Large-Child Uniqueness — every odd prime `r > T_q` covers AT MOST ONE odd `t < r`!): -/
theorem gp_large_child_unique_odd_t_init (p A r t1 t2 : Nat)
    (hr : IsPrime r) (hr_odd : r % 2 = 1) (hA_pos : 0 < A % r)
    (ht1_odd : t1 % 2 = 1) (ht2_odd : t2 % 2 = 1) (ht1_lt : t1 < r) (ht2_lt : t2 < r)
    (h1 : (p + A * t1 * t1) % r = 0) (h2 : (p + A * t2 * t2) % r = 0) :
    t1 = t2 := by
  have hord : ∀ u v : Nat, u ≤ v → u % 2 = 1 → v % 2 = 1 → u < r → v < r →
      (p + A * u * u) % r = 0 → (p + A * v * v) % r = 0 → u = v := by
    intro u v huv hu_odd hv_odd hu_lt hv_lt hu hv
    have hd1 : r ∣ p + A * u * u := Nat.dvd_of_mod_eq_zero hu
    have hd2 : r ∣ p + A * v * v := Nat.dvd_of_mod_eq_zero hv
    have hdiff_eq : (p + A * u * u) + A * (v * v - u * u) = p + A * v * v := by
      have hsq_le : u * u ≤ v * v := Nat.mul_le_mul huv huv
      rw [Nat.mul_sub_left_distrib]
      have ha : A * u * u = A * (u * u) := by ac_rfl
      have hb : A * v * v = A * (v * v) := by ac_rfl
      rw [ha, hb]
      have : A * (u * u) ≤ A * (v * v) := Nat.mul_le_mul_left A hsq_le
      omega
    have hr_dvd_A_diff : r ∣ A * (v * v - u * u) :=
      dvd_of_dvd_add_left hd1 (by rw [hdiff_eq]; exact hd2)
    have hr_nd_A : ¬ (r ∣ A) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    have hr_dvd_sq : r ∣ (v - u) * (v + u) := by
      rw [← diff_sq_identity u v huv]
      rcases prime_dvd_mul hr hr_dvd_A_diff with hA | hsq
      · exact absurd hA hr_nd_A
      · exact hsq
    rcases prime_dvd_mul hr hr_dvd_sq with hsub | hadd
    · rcases hsub with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k' => have : r ≤ r * (k' + 1) := by rw [Nat.mul_succ]; omega
                   omega
    · rcases hadd with ⟨k, hk⟩
      have hk1 : k = 1 := by
        cases k with
        | zero => simp at hk; omega
        | succ k' =>
          cases k' with
          | zero => rfl
          | succ k'' =>
            have hge2r : 2 * r ≤ r * (k'' + 2) := by
              rw [Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r (by omega)
            have hlt2r : v + u < 2 * r := by omega
            rw [hk] at hlt2r
            exact absurd hlt2r (Nat.not_lt_of_ge hge2r)
      subst hk1; rw [Nat.mul_one] at hk; omega
  by_cases hle : t1 ≤ t2
  · exact hord t1 t2 hle ht1_odd ht2_odd ht1_lt ht2_lt h1 h2
  · exact (hord t2 t1 (by omega) ht2_odd ht1_odd ht2_lt ht1_lt h2 h1).symm

/-- Helper: Any `Bool` predicate on `[0, n)` without 2 distinct true inputs has `countLt n P ≤ 1`,
    and without 3 distinct true inputs has `countLt n P ≤ 2`. -/
theorem countLt_eq_zero_of_all_false (n : Nat) (P : Nat → Bool) (h : ∀ i < n, P i = false) :
    countLt n P = 0 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp [countLt, h n' (Nat.lt_succ_self n'), ih (fun i hi => h i (by omega))]

theorem countLt_le_one_of_unique (n : Nat) (P : Nat → Bool)
    (huniq : ∀ i j, i < n → j < n → P i = true → P j = true → i = j) :
    countLt n P ≤ 1 := by
  induction n with
  | zero => simp [countLt]
  | succ n' ih =>
    simp only [countLt]
    cases hp : P n' with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun i j hi hj => huniq i j (by omega) (by omega))
    | true =>
      simp only [↓reduceIte]
      have h0 : countLt n' P = 0 := by
        apply countLt_eq_zero_of_all_false
        intro i hi
        cases hpi : P i with
        | false => rfl
        | true => have := huniq i n' (by omega) (Nat.lt_succ_self n') hpi hp; omega
      omega

theorem countLt_le_two_of_no_three (n : Nat) (P : Nat → Bool)
    (hno3 : ∀ i j k, i < j → j < k → k < n → P i = true → P j = true → P k = true → False) :
    countLt n P ≤ 2 := by
  induction n with
  | zero => simp [countLt]
  | succ n' ih =>
    simp only [countLt]
    cases hp : P n' with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun i j k hij hjk hk => hno3 i j k hij hjk (by omega))
    | true =>
      simp only [↓reduceIte]
      have hle1 : countLt n' P ≤ 1 := by
        apply countLt_le_one_of_unique
        intro i j hi hj hpi hpj
        by_cases hij : i < j
        · exact absurd (hno3 i j n' hij hj (Nat.lt_succ_self n') hpi hpj hp) id
        · by_cases hji : j < i
          · exact absurd (hno3 j i n' hji hi (Nat.lt_succ_self n') hpj hpi hp) id
          · omega
      omega

/-- Theorem 30c (Block Root Bound — every odd prime `r` hits AT MOST 2 odd shifts in any block of `r`
    consecutive odd numbers, hence AT MOST `2 * ⌈N / r⌉` in `[0, N)`!): -/
theorem gp_block_at_most_two_odd_roots_init (p A r k : Nat)
    (hr : IsPrime r) (hr_odd : r % 2 = 1) (hA_pos : 0 < A % r) :
    countLt r (fun i => decide ((p + A * (2 * (k + i) + 1) * (2 * (k + i) + 1)) % r = 0)) ≤ 2 := by
  apply countLt_le_two_of_no_three
  intro i1 i2 i3 h12 h23 h3r hp1 hp2 hp3
  have h1 : (p + A * (2 * (k + i1) + 1) * (2 * (k + i1) + 1)) % r = 0 := of_decide_eq_true hp1
  have h2 : (p + A * (2 * (k + i2) + 1) * (2 * (k + i2) + 1)) % r = 0 := of_decide_eq_true hp2
  have h3 : (p + A * (2 * (k + i3) + 1) * (2 * (k + i3) + 1)) % r = 0 := of_decide_eq_true hp3
  have hnd_two_diff : ∀ a b : Nat, a < b → b < r → ¬ (r ∣ 2 * (b - a)) := by
    intro a b hab hbr hdvd
    rcases prime_dvd_mul hr hdvd with h2r | hba
    · have := Nat.le_of_dvd (by decide) h2r; omega
    · have := Nat.le_of_dvd (by omega) hba; omega
  have hsum_dvd : ∀ a b : Nat, a < b → b < r →
      (p + A * (2 * (k + a) + 1) * (2 * (k + a) + 1)) % r = 0 →
      (p + A * (2 * (k + b) + 1) * (2 * (k + b) + 1)) % r = 0 →
      r ∣ (2 * (k + b) + 1) + (2 * (k + a) + 1) := by
    intro a b hab hbr ha hb
    let u := 2 * (k + a) + 1
    let v := 2 * (k + b) + 1
    have huv : u ≤ v := by dsimp only [u, v]; omega
    have hdiff_eq : (p + A * u * u) + A * (v * v - u * u) = p + A * v * v := by
      have hsq_le : u * u ≤ v * v := Nat.mul_le_mul huv huv
      rw [Nat.mul_sub_left_distrib]
      have h1a : A * u * u = A * (u * u) := by ac_rfl
      have h1b : A * v * v = A * (v * v) := by ac_rfl
      rw [h1a, h1b]
      have : A * (u * u) ≤ A * (v * v) := Nat.mul_le_mul_left A hsq_le
      omega
    have hr_dvd_A : r ∣ A * (v * v - u * u) :=
      dvd_of_dvd_add_left (Nat.dvd_of_mod_eq_zero ha) (by rw [hdiff_eq]; exact Nat.dvd_of_mod_eq_zero hb)
    have hr_nd_A : ¬ (r ∣ A) := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    have hr_dvd_sq : r ∣ (v - u) * (v + u) := by
      rw [← diff_sq_identity u v huv]
      rcases prime_dvd_mul hr hr_dvd_A with hA' | hsq'
      · exact absurd hA' hr_nd_A
      · exact hsq'
    rcases prime_dvd_mul hr hr_dvd_sq with hsub | hadd
    · have hvmu : v - u = 2 * (b - a) := by dsimp only [u, v]; omega
      rw [hvmu] at hsub
      exact absurd hsub (hnd_two_diff a b hab hbr)
    · exact hadd
  have hs12 := hsum_dvd i1 i2 h12 (by omega) h1 h2
  have hs13 := hsum_dvd i1 i3 (by omega) h3r h1 h3
  have hsub23 : (2 * (k + i2) + 1 + (2 * (k + i1) + 1)) + 2 * (i3 - i2) =
      (2 * (k + i3) + 1 + (2 * (k + i1) + 1)) := by omega
  have hr23 : r ∣ 2 * (i3 - i2) := dvd_of_dvd_add_left hs12 (by rw [hsub23]; exact hs13)
  exact hnd_two_diff i2 i3 h23 h3r hr23

theorem countLt_add (a b : Nat) (P : Nat → Bool) :
    countLt (a + b) P = countLt a P + countLt b (fun i => P (a + i)) := by
  induction b with
  | zero => simp [countLt]
  | succ b' ih =>
    have h1 : a + (b' + 1) = (a + b') + 1 := by omega
    rw [h1, countLt, countLt, ih]; omega

theorem countLt_mono (a b : Nat) (hab : a ≤ b) (P : Nat → Bool) :
    countLt a P ≤ countLt b P := by
  have heq : b = a + (b - a) := by omega
  rw [heq, countLt_add]; omega

theorem gp_prefix_at_most_two_ceil_init (p A r N : Nat)
    (hr : IsPrime r) (hr_odd : r % 2 = 1) (hA_pos : 0 < A % r) :
    countLt N (fun j => decide ((p + A * (2 * j + 1) * (2 * j + 1)) % r = 0)) ≤
      2 * ((N + r - 1) / r) := by
  have hr_pos : 0 < r := by have := hr.1; omega
  let q := (N + r - 1) / r
  have hN_le : N ≤ q * r := by
    have hdiv := Nat.div_add_mod (N + r - 1) r
    have hmod := Nat.mod_lt (N + r - 1) hr_pos
    have hcomm : r * ((N + r - 1) / r) = ((N + r - 1) / r) * r := Nat.mul_comm r _
    dsimp only [q]
    omega
  have hblocks : ∀ m : Nat,
      countLt (m * r) (fun j => decide ((p + A * (2 * j + 1) * (2 * j + 1)) % r = 0)) ≤ 2 * m := by
    intro m
    induction m with
    | zero => simp [countLt]
    | succ m' ih =>
      have hmul : (m' + 1) * r = m' * r + r := Nat.add_mul m' 1 r |>.trans (by simp)
      rw [hmul, countLt_add]
      have hblk := gp_block_at_most_two_odd_roots_init p A r (m' * r) hr hr_odd hA_pos
      omega
  exact Nat.le_trans (countLt_mono N (q * r) hN_le _) (hblocks q)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_map_le (L : List Nat) (f g : Nat → Nat) (h : ∀ r ∈ L, f r ≤ g r) :
    listSum (L.map f) ≤ listSum (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map, listSum]
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun r hr => h r (List.Mem.tail x hr))
    omega

theorem listSum_map_const_le (L : List Nat) (f : Nat → Nat) (M : Nat) (h : ∀ r ∈ L, f r ≤ M) :
    listSum (L.map f) ≤ L.length * M := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map, listSum, List.length]
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun r hr => h r (List.Mem.tail x hr))
    have hmul : (xs.length + 1) * M = M + xs.length * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem listSum_map_step_gt (L : List Nat) (f g : Nat → Nat)
    (hle : ∀ r ∈ L, f r ≤ g r) (r0 : Nat) (hr0 : r0 ∈ L) (hgt : f r0 + 1 ≤ g r0) :
    listSum (L.map f) + 1 ≤ listSum (L.map g) := by
  induction L with
  | nil => cases hr0
  | cons x xs ih =>
    simp only [List.map, listSum]
    cases hr0 with
    | head =>
      have hxs := listSum_map_le xs f g (fun r hr => hle r (List.Mem.tail r0 hr))
      omega
    | tail _ hmem =>
      have hx := hle x (List.Mem.head xs)
      have hxs := ih (fun r hr => hle r (List.Mem.tail x hr)) hmem
      omega

theorem countLt_le_listSum_of_cover (N : Nat) (L : List Nat) (P : Nat → Nat → Bool)
    (hcov : ∀ j < N, ∃ r ∈ L, P r j = true) :
    N ≤ listSum (L.map (fun r => countLt N (P r))) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N' ih =>
    have hprev := ih (fun j hj => hcov j (by omega))
    rcases hcov N' (Nat.lt_succ_self N') with ⟨r0, hr0, hpr0⟩
    have hstep : listSum (L.map (fun r => countLt N' (P r))) + 1 ≤
        listSum (L.map (fun r => countLt (N' + 1) (P r))) := by
      apply listSum_map_step_gt L (fun r => countLt N' (P r)) (fun r => countLt (N' + 1) (P r))
      · intro r _; simp only [countLt]; cases P r N' <;> simp
      · exact hr0
      · simp only [countLt, hpr0, ↓reduceIte]; omega
    omega

/-- Theorem 30d (UNCONDITIONAL Closed-Set Expansion & Harmonic-Weight Lower Bound on `G_p` —
    ZERO GRH, ZERO Conjectures, 100% Pure `Init`!):
    For EVERY hard prime `p`, EVERY failing vertex `q ∈ V_p`, EVERY odd-source count `N` such that
    `∀ j < N, sigma4 q * q * (2*j + 1)^2 < 3 * p`, and ANY finite list `L` of odd prime children covering
    all Type II outgoing edges of `q` (`∀ r, IsGpEdgeTypeII p q r → r ∈ L` and `∀ r ∈ L, IsPrime r ∧ r % 2 = 1 ∧ 0 < (sigma4 q * q) % r`):
    1. **Harmonic-Weight Bound**:
       `N ≤ listSum (L.map (fun r => if 2 * N ≤ r then 1 else 2 * ((N + r - 1) / r)))`
    2. **Explicit Size Lower Bound**:
       If `∀ r ∈ L, ell ≤ r` (e.g. `ell = ell(p)` is the least QNR prime), then
       `N ≤ L.length * (2 * ((N + ell - 1) / ell))`! -/
theorem gp_closed_set_harmonic_lower_bound_init (p q N ell : Nat) (L : List Nat)
    (hp : IsPrime p) (hh : IsHardMod840 p) (hq : IsGpVertex p q)
    (hfail : ∀ t : Nat, IsGpSource p q t → ¬ GpSourceSuccessTypeII p q t)
    (hN_valid : ∀ j < N, sigma4 q * q * (2 * j + 1) * (2 * j + 1) < 3 * p)
    (hL_primes : ∀ r ∈ L, IsPrime r ∧ r % 2 = 1 ∧ 0 < (sigma4 q * q) % r)
    (hL_cover : ∀ r : Nat, IsGpEdgeTypeII p q r → r ∈ L) :
    N ≤ listSum (L.map (fun r => if 2 * N ≤ r then 1 else 2 * ((N + r - 1) / r))) ∧
    ((0 < ell ∧ ∀ r ∈ L, ell ≤ r) → N ≤ L.length * (2 * ((N + ell - 1) / ell))) := by
  let A := sigma4 q * q
  let P : Nat → Nat → Bool := fun r j => decide ((p + A * (2 * j + 1) * (2 * j + 1)) % r = 0)
  have hcov : ∀ j < N, ∃ r ∈ L, P r j = true := by
    intro j hj
    have hsrc : IsGpSource p q (2 * j + 1) := ⟨by omega, by omega, hN_valid j hj⟩
    rcases gp_failing_vertex_odd_t_hit_init p q (2 * j + 1) hp hh hq hsrc (hfail (2 * j + 1) hsrc) with
      ⟨r, hedge, _, hmod⟩
    exact ⟨r, hL_cover r hedge, decide_eq_true hmod⟩
  have hsum := countLt_le_listSum_of_cover N L P hcov
  have hbound_r : ∀ r ∈ L, countLt N (P r) ≤ if 2 * N ≤ r then 1 else 2 * ((N + r - 1) / r) := by
    intro r hrL
    rcases hL_primes r hrL with ⟨hrp, hrodd, hApos⟩
    by_cases hbig : 2 * N ≤ r
    · simp only [hbig, ↓reduceIte]
      apply countLt_le_one_of_unique
      intro i j hi hj hpi hpj
      have ht_eq := gp_large_child_unique_odd_t_init p A r (2 * i + 1) (2 * j + 1)
        hrp hrodd hApos (by omega) (by omega) (by omega) (by omega)
        (of_decide_eq_true hpi) (of_decide_eq_true hpj)
      omega
    · simp only [hbig, ↓reduceIte]
      exact gp_prefix_at_most_two_ceil_init p A r N hrp hrodd hApos
  have hharm : N ≤ listSum (L.map (fun r => if 2 * N ≤ r then 1 else 2 * ((N + r - 1) / r))) :=
    Nat.le_trans hsum (listSum_map_le L (fun r => countLt N (P r)) _ hbound_r)
  refine ⟨hharm, ?_⟩
  rintro ⟨hell0, hge_ell⟩
  by_cases hN0 : N = 0
  · subst hN0; exact Nat.zero_le _
  · have hle_const : listSum (L.map (fun r => if 2 * N ≤ r then 1 else 2 * ((N + r - 1) / r))) ≤
        L.length * (2 * ((N + ell - 1) / ell)) := by
      apply listSum_map_const_le
      intro r hrL
      have hle := hge_ell r hrL
      by_cases hbig : 2 * N ≤ r
      · simp only [hbig, ↓reduceIte]
        have hceil_pos : 1 ≤ (N + ell - 1) / ell := by
          have : ell ≤ N + ell - 1 := by omega
          exact Nat.le_div_iff_mul_le hell0 |>.mpr (by omega)
        omega
      · simp only [hbig, ↓reduceIte]
        have hdiv_le : (N + r - 1) / r ≤ (N + ell - 1) / ell := by
          have h1 : (N - 1) / r ≤ (N - 1) / ell := Nat.div_le_div_left hle hell0
          have heq1 : (N + r - 1) / r = (N - 1) / r + 1 := by
            have : N + r - 1 = (N - 1) + r := by omega
            rw [this, Nat.add_div_right (N - 1) (by omega)]
          have heq2 : (N + ell - 1) / ell = (N - 1) / ell + 1 := by
            have : N + ell - 1 = (N - 1) + ell := by omega
            rw [this, Nat.add_div_right (N - 1) hell0]
          omega
        omega
    exact Nat.le_trans hharm hle_const


/-! ### Section 8: Generalized `h`-Bound + Exact Equality Criterion (`>>18`/`>>20`), `3c ≤ p + 4` (`>>49`),
    `J = 7` Elimination, and First Lean 4 Formalization of 46-Class `23c ≤ p + 144` & `31c ≤ p + 256` -/

/-- Theorem 31a (Generalized `h`-Bound Identity & Exact Equality Criterion — fixes `>>17`'s `J = V = 3`
    equality slip noted in `>>18`/`>>20` and generalizes to arbitrary `h ≥ 1`):
    Under `w * p = 4 * J * V - J - V`, `w * c = J + V`, `0 < w`, `1 ≤ h`, `h ≤ J`, `h ≤ V`:
    (1) `w * (p + 4 * h * h) = w * ((4 * h - 1) * c) + 4 * ((J - h) * (V - h)) + 4 * h * h * (w - 1)`,
    (2) `(4 * h - 1) * c ≤ p + 4 * h * h`,
    (3) `(4 * h - 1) * c = p + 4 * h * h ↔ w = 1 ∧ (J = h ∨ V = h)`! -/
theorem type2_general_h_bound_and_eq_iff_init (p c J V w h : Nat)
    (hw0 : 0 < w) (hh1 : 1 ≤ h) (hJ : h ≤ J) (hV : h ≤ V)
    (hwp : w * p = 4 * J * V - J - V) (hwc : w * c = J + V) :
    w * (p + 4 * h * h) = w * ((4 * h - 1) * c) + 4 * ((J - h) * (V - h)) + 4 * h * h * (w - 1) ∧
    (4 * h - 1) * c ≤ p + 4 * h * h ∧
    ((4 * h - 1) * c = p + 4 * h * h ↔ w = 1 ∧ (J = h ∨ V = h)) := by
  have hexp : (J - h) * (V - h) + h * J + h * V = J * V + h * h := by
    have hJa : (J - h) + h = J := by omega
    have hVb : (V - h) + h = V := by omega
    have hm : ((J - h) + h) * ((V - h) + h) = (J - h) * (V - h) + h * (J - h) + h * (V - h) + h * h := by
      simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
    rw [hJa, hVb] at hm
    have h1 : h * (J - h) + h * h = h * J := by rw [← Nat.mul_add, hJa]
    have h2 : h * (V - h) + h * h = h * V := by rw [← Nat.mul_add, hVb]
    omega
  have hJV_ge : J + V ≤ 4 * (J * V) := by
    have hJ1 : J ≤ J * V := by have := Nat.mul_le_mul_left J (by omega : 1 ≤ V); rw [Nat.mul_one] at this; exact this
    have hV1 : V ≤ J * V := by have := Nat.mul_le_mul_right V (by omega : 1 ≤ J); rw [Nat.one_mul] at this; exact this
    omega
  have hid : w * (p + 4 * h * h) =
      w * ((4 * h - 1) * c) + 4 * ((J - h) * (V - h)) + 4 * h * h * (w - 1) := by
    have hl : w * (p + 4 * h * h) = w * p + 4 * h * h * w := by rw [Nat.mul_add]; ac_rfl
    have hr : w * ((4 * h - 1) * c) = (4 * h - 1) * (w * c) := by ac_rfl
    have hw_sub : 4 * h * h * (w - 1) + 4 * h * h = 4 * h * h * w := by
      have : (w - 1) + 1 = w := by omega
      calc 4 * h * h * (w - 1) + 4 * h * h = 4 * h * h * (w - 1) + 4 * h * h * 1 := by rw [Nat.mul_one]
        _ = 4 * h * h * ((w - 1) + 1) := by rw [← Nat.mul_add]
        _ = 4 * h * h * w := by rw [this]
    have h4hm : (4 * h - 1) * (J + V) + (J + V) = 4 * (h * J + h * V) := by
      calc (4 * h - 1) * (J + V) + (J + V) = (4 * h - 1) * (J + V) + 1 * (J + V) := by rw [Nat.one_mul]
        _ = ((4 * h - 1) + 1) * (J + V) := by rw [← Nat.add_mul]
        _ = (4 * h) * (J + V) := by rw [show (4 * h - 1) + 1 = 4 * h by omega]
        _ = 4 * (h * J + h * V) := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    have h4JV : 4 * J * V = 4 * (J * V) := by ac_rfl
    have h4hh : 4 * h * h = 4 * (h * h) := by ac_rfl
    rw [hl, hr, hwp, hwc, h4JV]
    have hexp4 : 4 * ((J - h) * (V - h)) + 4 * (h * J + h * V) = 4 * (J * V) + 4 * (h * h) := by omega
    rw [h4hh] at hw_sub ⊢
    omega
  have hineq : (4 * h - 1) * c ≤ p + 4 * h * h := by
    by_cases hgt : p + 4 * h * h < (4 * h - 1) * c
    · have := Nat.mul_lt_mul_of_pos_left hgt hw0; omega
    · omega
  refine ⟨hid, hineq, ?_⟩
  constructor
  · intro heq
    rw [heq] at hid
    have hzero : 4 * ((J - h) * (V - h)) + 4 * h * h * (w - 1) = 0 := by omega
    have hhh_pos : 0 < 4 * h * h := by
      have h1 : 0 < h * h := Nat.mul_pos hh1 hh1
      have h2 : 4 * h * h = 4 * (h * h) := by ac_rfl
      rw [h2]; omega
    have hw1 : w = 1 := by
      by_cases hne : w ≠ 1
      · have : 4 * h * h ≤ 4 * h * h * (w - 1) := by
          have := Nat.mul_le_mul_left (4 * h * h) (by omega : 1 ≤ w - 1); rw [Nat.mul_one] at this; exact this
        omega
      · omega
    have hprod0 : (J - h) * (V - h) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hprod0 with hJh | hVh
    · exact ⟨hw1, Or.inl (by omega)⟩
    · exact ⟨hw1, Or.inr (by omega)⟩
  · rintro ⟨hw1, hJV⟩
    subst hw1
    have hprod0 : (J - h) * (V - h) = 0 := by
      rcases hJV with rfl | rfl <;> simp
    rw [hprod0] at hid
    simp only [Nat.one_mul, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hid
    exact hid.symm

/-- Theorem 31b (Universal Type II Shift Bound `3 * c ≤ p + 4` for ALL Primes `p` — answers `>>49` §4
    for both `d ∣ x^2` and two-divisor `d1, d2 ∣ x` forms in Pure `Init`!): -/
theorem type2_universal_3c_bound_init (p c d : Nat) (hp : IsPrime p)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0)
    (hd_pos : 0 < d) (hd_dvd : d ∣ ((p + c) / 4) * ((p + c) / 4))
    (hII : (d + (p + c) / 4) % c = 0) :
    3 * c ≤ p + 4 := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases (type2_odd_shift_iff_dual_J_d p c d hp hc_odd hp_ndvd_c h4 hd_pos).mp ⟨hd_dvd, hII⟩
    with ⟨J, hJ0, ⟨w, hw_eq⟩, heq⟩
  have hsym := dual_J_d_conjugate_symmetry p J d w c hp0 hJ0 hd_pos hw_eq heq
  rcases hsym with ⟨hw0, hV0, _, _, _, hwp, hwc⟩
  exact (type2_general_h_bound_and_eq_iff_init p c J (w * c - J) w 1 hw0 (by decide) hJ0 hV0 hwp hwc).2.1

/-- Theorem 32a (Complete Pure-`Init` Dual-Coordinate Elimination of `J ∈ {5, 6, 7}` on Hard Primes,
    formalizing `>>20`/`>>21` for the first time in Lean 4!):
    - `J = 7` is IMPOSSIBLE on ALL 6 mod-840 hard classes (via mod 3!).
    - `J = 5` requires `p % 19 ∈ {14, 15, 18}` (impossible on all 46 classes of `#175`, where `p % 19 ∈ {1, 13, 17}`!).
    - `J = 6` requires `p % 23 ∈ {7, 10, 11, 15, 17, 19, 20, 21, 22}`! -/
theorem hard_prime_no_dual_J_5_6_7_init (p J d c : Nat) (hh : IsHardMod840 p)
    (hd : 0 < d) (hdvd : d ∣ J * J) (heq : (4 * J - 1) * c = p + 4 * d) :
    J ≠ 7 ∧
    ((p % 19 ≠ 14 ∧ p % 19 ≠ 15 ∧ p % 19 ≠ 18) → J ≠ 5) ∧
    ((p % 23 ≠ 7 ∧ p % 23 ≠ 10 ∧ p % 23 ≠ 11 ∧ p % 23 ≠ 15 ∧ p % 23 ≠ 17 ∧
      p % 23 ≠ 19 ∧ p % 23 ≠ 20 ∧ p % 23 ≠ 21 ∧ p % 23 ≠ 22) → J ≠ 6) := by
  rcases hard_mod840_local_residues p hh with ⟨_, hp3, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `J = 7`: `27 * c = p + 4 * d`, `d ∣ 49 -> d ∈ {1, 7, 49}`, all `d % 3 = 1`, contradicting `p % 3 = 1`!
    intro hJ7; subst hJ7
    have hd_le : d ≤ 49 := Nat.le_of_dvd (by decide) hdvd
    have hd_mod3 : d % 3 = 1 := by
      have hmod0 : 49 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcheck : ∀ k, k ≤ 49 → 0 < k → 49 % k = 0 → k = 1 ∨ k = 7 ∨ k = 49 := by
        intro k hk
        match k with
        | 0 => omega
        | 1 => intros; exact Or.inl rfl
        | 7 => intros; exact Or.inr (Or.inl rfl)
        | 49 => intros; exact Or.inr (Or.inr rfl)
        | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
          21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 |
          38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 => intro _ h0; contradiction
        | _ + 50 => omega
      rcases hcheck d hd_le hd hmod0 with rfl | rfl | rfl <;> decide
    have hm3 : (27 * c) % 3 = (p + 4 * d) % 3 := by simp at heq; rw [heq]
    omega
  · -- `J = 5`: `19 * c = p + 4 * d`, `d ∣ 25 -> d ∈ {1, 5, 25}` -> `p % 19 ∈ {15, 18, 14}`!
    rintro ⟨hn14, hn15, hn18⟩ hJ5; subst hJ5
    have hd_le : d ≤ 25 := Nat.le_of_dvd (by decide) hdvd
    have hmod0 : 25 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hcheck : ∀ k, k ≤ 25 → 0 < k → 25 % k = 0 → k = 1 ∨ k = 5 ∨ k = 25 := by
      intro k hk
      match k with
      | 0 => omega
      | 1 => intros; exact Or.inl rfl
      | 5 => intros; exact Or.inr (Or.inl rfl)
      | 25 => intros; exact Or.inr (Or.inr rfl)
      | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
        21 | 22 | 23 | 24 => intro _ h0; contradiction
      | _ + 26 => omega
    have hm19 : (19 * c) % 19 = (p + 4 * d) % 19 := by simp at heq; rw [heq]
    rcases hcheck d hd_le hd hmod0 with rfl | rfl | rfl <;> omega
  · -- `J = 6`: `23 * c = p + 4 * d`, `d ∣ 36 -> d ∈ {1,2,3,4,6,9,12,18,36}`!
    rintro ⟨hn7, hn10, hn11, hn15, hn17, hn19, hn20, hn21, hn22⟩ hJ6; subst hJ6
    have hd_le : d ≤ 36 := Nat.le_of_dvd (by decide) hdvd
    have hmod0 : 36 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hcheck : ∀ k, k ≤ 36 → 0 < k → 36 % k = 0 →
        k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 9 ∨ k = 12 ∨ k = 18 ∨ k = 36 := by
      intro k hk
      match k with
      | 0 => omega
      | 1 => intros; exact Or.inl rfl
      | 2 => intros; exact Or.inr (Or.inl rfl)
      | 3 => intros; exact Or.inr (Or.inr (Or.inl rfl))
      | 4 => intros; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 6 => intros; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 9 => intros; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 12 => intros; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | 18 => intros; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | 36 => intros; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      | 5 | 7 | 8 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
        27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => intro _ h0; contradiction
      | _ + 37 => omega
    have hm23 : (23 * c) % 23 = (p + 4 * d) % 23 := by simp at heq; rw [heq]
    rcases hcheck d hd_le hd hmod0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Theorem 32b (First Lean 4 Formalization of 46-Class `23 * c ≤ p + 144` & `31 * c ≤ p + 256` —
    Pure `Init`, ZERO Mathlib!): -/
theorem type2_46class_bound_23c_and_31c_init (p c d : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (h11 : p % 11 ≠ 7 ∧ p % 11 ≠ 8 ∧ p % 11 ≠ 10)
    (h19 : p % 19 ≠ 14 ∧ p % 19 ≠ 15 ∧ p % 19 ≠ 18)
    (hc_odd : c % 2 = 1) (hp_ndvd_c : ¬ (p ∣ c)) (h4 : (p + c) % 4 = 0)
    (hd_pos : 0 < d) (hd_dvd : d ∣ ((p + c) / 4) * ((p + c) / 4))
    (hII : (d + (p + c) / 4) % c = 0) :
    23 * c ≤ p + 144 ∧
    ((p % 23 ≠ 7 ∧ p % 23 ≠ 10 ∧ p % 23 ≠ 11 ∧ p % 23 ≠ 15 ∧ p % 23 ≠ 17 ∧
      p % 23 ≠ 19 ∧ p % 23 ≠ 20 ∧ p % 23 ≠ 21 ∧ p % 23 ≠ 22) → 31 * c ≤ p + 256) := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases (type2_odd_shift_iff_dual_J_d p c d hp hc_odd hp_ndvd_c h4 hd_pos).mp ⟨hd_dvd, hII⟩
    with ⟨J, hJ0, ⟨w, hw_eq⟩, heq⟩
  have hsym := dual_J_d_conjugate_symmetry p J d w c hp0 hJ0 hd_pos hw_eq heq
  let V := w * c - J
  let e := w * (c * c) + d - 2 * J * c
  change 0 < w ∧ 0 < V ∧ 0 < e ∧ V * V = e * w ∧ (4 * V - 1) * c = p + 4 * e ∧
    w * p = 4 * J * V - J - V ∧ w * c = J + V at hsym
  rcases hsym with ⟨hw0, hV0, he0, hV2, h4V, hwp, hwc⟩
  rcases hard_prime_no_dual_J_1_2_4 p J d c hh hd_pos ⟨w, hw_eq⟩ heq with ⟨hJ1, hJ2, hJ4, hJ3_imp⟩
  rcases hard_prime_no_dual_J_1_2_4 p V e c hh he0 ⟨w, hV2⟩ h4V with ⟨hV1, hV2_ne, hV4, hV3_imp⟩
  rcases hard_prime_no_dual_J_5_6_7_init p J d c hh hd_pos ⟨w, hw_eq⟩ heq with ⟨hJ7, hJ5_imp, hJ6_imp⟩
  rcases hard_prime_no_dual_J_5_6_7_init p V e c hh he0 ⟨w, hV2⟩ h4V with ⟨hV7, hV5_imp, hV6_imp⟩
  have hJ3 := hJ3_imp h11
  have hV3 := hV3_imp h11
  have hJ5 := hJ5_imp h19
  have hV5 := hV5_imp h19
  have hge6 : ∀ n : Nat, 0 < n → n ≠ 1 → n ≠ 2 → n ≠ 3 → n ≠ 4 → n ≠ 5 → 6 ≤ n := by
    intro n _ _ _ _ _ _; omega
  have hge8 : ∀ n : Nat, 6 ≤ n → n ≠ 6 → n ≠ 7 → 8 ≤ n := by
    intro n _ _ _; omega
  have hJ6_ge : 6 ≤ J := hge6 J hJ0 hJ1 hJ2 hJ3 hJ4 hJ5
  have hV6_ge : 6 ≤ V := hge6 V hV0 hV1 hV2_ne hV3 hV4 hV5
  refine ⟨?_, ?_⟩
  · exact (type2_general_h_bound_and_eq_iff_init p c J V w 6 hw0 (by decide) hJ6_ge hV6_ge hwp hwc).2.1
  · intro h23
    have hJ6 := hJ6_imp h23
    have hV6 := hV6_imp h23
    have hJ8_ge : 8 ≤ J := hge8 J hJ6_ge hJ6 hJ7
    have hV8_ge : 8 ≤ V := hge8 V hV6_ge hV6 hV7
    exact (type2_general_h_bound_and_eq_iff_init p c J V w 8 hw0 (by decide) hJ8_ge hV8_ge hwp hwc).2.1


/-! ### Axiom Verification for All Main Core Theorems (Pure `Init` — Zero `sorryAx`, Zero Mathlib!) -/
#print axioms es_all_of_Qleast_square_type2_sharp
#print axioms quadratic_reciprocity_init
#print axioms second_supplementary_init
#print axioms jacobiInit_reciprocity
#print axioms vertex23_type2_universal_sink_1488
#print axioms typeII_two_divisors_iff_sq_witness_init
#print axioms typeII_sign_init
#print axioms typeI_sign_sharpened_init
#print axioms odd_square_no_typeII_or_typeI_coprime_witness_init
#print axioms column_sign_law_init
#print axioms Kd_empty_for_odd_square_init
#print axioms two_hop_aux_char_iff_init
#print axioms two_hop_saturation_Fplus_init
#print axioms gp_failing_vertex_odd_t_hit_init
#print axioms gp_large_child_unique_odd_t_init
#print axioms gp_block_at_most_two_odd_roots_init
#print axioms gp_closed_set_harmonic_lower_bound_init
#print axioms type2_general_h_bound_and_eq_iff_init
#print axioms type2_universal_3c_bound_init
#print axioms hard_prime_no_dual_J_5_6_7_init
#print axioms type2_46class_bound_23c_and_31c_init
