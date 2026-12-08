/-
  Part2MetaTrunk20261208.lean
  Standalone Lean 4 (v4.34.0, pure Init, zero external imports, no sorry/admit/axiom/unsafe/native_decide)
  Meta-Structural Synthesis for Outcasts Erdős–Straus Part 2 (`6795df6a-7582-404c-9cb2-bec42557c5ce`, >>1–>>16):

    Section 1 (Self-Contained Mod-840 & Mod-11 Hard-Prime Reduction in Pure `Init`):
      1. `es_all_iff_hard_primes_init` (`(forall n >= 2, ES n) <-> (forall hard prime p, ES p)`)
      2. `prime_mod8_one_exists_odd_prime_qnr` (existence of least odd prime QNR `ell < p` for `p ≡ 1 (mod 8)`)
      3. `es_of_mod11_seven_eight_ten` & `es_all_iff_hard_mod840_and_mod11` (`p % 11 ∈ {7, 8, 10} -> ES p`)

    Section 2 (Dual `(J, d)` Reparametrization & Sharp Universal Type II Shift Bounds `11c <= p+36`, `19c <= p+100`):
      4. `es_of_dual_J_d` (`d | J^2 /\ (4*J - 1)*c = p + 4*d -> ES p` with zero side inequalities)
      5. `es_of_p_plus_4m2_div` & `es_of_p_plus_4_div_mod4_three` (`r ≡ -1 (mod 4m)` dividing `p + 4m^2` implies `ES p`)
      6. `type2_odd_shift_iff_dual_J_d` (exact equivalence between odd-shift Type II and `(4*J - 1)*c = p + 4*d`, `d | J^2`)
      7. `dual_J_d_conjugate_symmetry` (conjugate pair `(V, e)` with `e | V^2`, `(4*V - 1)*c = p + 4*e`, `w*p = 4*J*V - J - V`)
      8. `hard_prime_no_dual_J_1_2_4` (`J ∉ {1, 2, 4}` on all mod-840 hard primes, and `J != 3` outside `p % 11 ∈ {7, 8, 10}`)
      9. `type2_hard_universal_bound_11c` (`11*c <= p + 36` on ALL hard primes, sharp at `p = 1801, c = 167`) &
         `type2_hard_mod11_bound_19c` (`19*c <= p + 100` outside `p % 11 ∈ {7, 8, 10}`, sharp at `p = 3529, c = 191`)
      10. `QleastSquareTypeII_implies_QleastSquare` & `es_all_of_Qleast_square_type2_sharp`

    Section 3 (Euler's Criterion, Gauss's Lemma, Full Quadratic Reciprocity, & Reciprocity Sign Law in Pure `Init`):
      11. `euler_criterion_init` (`IsQR p a <-> a^((p-1)/2) % p = 1`, `~IsQR p a <-> a^((p-1)/2) % p = p - 1`)
      12. `first_supplementary_law_init` & `nonqr_mul_nonqr_is_qr_init` (`IsQR r (r-1) <-> r % 4 = 1`)
      13. `gauss_lemma_init` (`IsQR p a <-> gaussMu p a % 2 = 0`)
      14. `quadratic_reciprocity_init` (Gauss's Full Quadratic Reciprocity Law for all odd primes `p != q` in pure `Init`)
      15. `dual_J_square_auto_gp_vertex` (Reciprocity Sign Law: `(4*J - 1)*c = p + 4*m^2` with `m | J` forces `(q/p) = -1` automatically!)

    Section 4 (Exact Local-Root Forced-Edge Equivalence, ParallaxSol's `r <= T_q + 2`, & 4 Exception Certificates):
      16. `gp_edge_iff_local_odd_root` & `gp_edge_type2_iff_local_odd_root` (exact `<->` for ALL odd primes `r < p`)
      17. `parallax_forced_edge_Tq_plus_2_init` (character-only `r <= T_q + 2` forced-edge theorem in pure `Init`)
      18. `QleastSquareTypeII_2521_8761` (formal closure of `p = 2521` and `p = 8761` via local-root forced chains)
      19. `QleastSquareTypeII_21121_31249` (formal closure of `p = 21121` and `p = 31249`, eliminating all `>>14`/`>>15` exceptions)

    Section 5 (Automatic-Divisor Universal Sink Machine & Multi-Root Unconditional `QleastSquareTypeII` Theorems):
      20. `auto_divisor_sink_sound` (general automatic-divisor sink theorem without factoring `x_t`)
      21. `vertex23_type2_universal_sink` (`q = 23, t = 1` pure-`Init` Type II sink covering 93.9% of hard primes with `~IsQR p 23`)
      22. `root17_multi_relay_QleastSquareTypeII` (unconditional `QleastSquareTypeII` for dominant root `ell = 17` across 4 relay paths)
      23. `multi_root_relay_to_23_QleastSquareTypeII` (unconditional `QleastSquareTypeII` across `ell ∈ {11,13,19,23,29,31,41,47,59}`)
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

theorem odd_prime_lt_11_cases (ell : Nat) (hp : IsPrime ell) (h3 : 3 ≤ ell) (hlt : ell < 11) :
    ell = 3 ∨ ell = 5 ∨ ell = 7 := by
  have hodd : ell % 2 = 1 := by
    by_cases h2 : ell % 2 = 0
    · rcases hp.2 2 ⟨ell / 2, by omega⟩ with h | h <;> omega
    · omega
  by_cases h9 : ell = 9
  · subst h9; exfalso; rcases hp.2 3 ⟨3, by decide⟩ with h | h <;> omega
  · omega

theorem odd_prime_lt_17_cases (ell : Nat) (hp : IsPrime ell) (h3 : 3 ≤ ell) (hlt : ell < 17) :
    ell = 3 ∨ ell = 5 ∨ ell = 7 ∨ ell = 11 ∨ ell = 13 := by
  have hodd : ell % 2 = 1 := by
    by_cases h2 : ell % 2 = 0
    · rcases hp.2 2 ⟨ell / 2, by omega⟩ with h | h <;> omega
    · omega
  by_cases h9 : ell = 9
  · subst h9; exfalso; rcases hp.2 3 ⟨3, by decide⟩ with h | h <;> omega
  · by_cases h15 : ell = 15
    · subst h15; exfalso; rcases hp.2 3 ⟨5, by decide⟩ with h | h <;> omega
    · omega

/-- Theorem 18: Formal Closure of `p = 2521` and `p = 8761` (`QleastSquareTypeII` & `QleastSquare`)
    via Exact Local-Root Forced Chains (`11 -> 29 -> 23` and `17 -> 47 -> 23`), eliminating 2 of `>>14`/`>>15`'s 3 exceptions! -/
theorem QleastSquareTypeII_2521_and_8761 :
    QleastSquareTypeII 2521 ∧ QleastSquare 2521 ∧
    QleastSquareTypeII 8761 ∧ QleastSquare 8761 := by
  have hp11 : IsPrime 11 := isPrime_of_noOddDiv_sqrt 11 1 (by decide) (by decide) (by decide) (by decide)
  have hp17 : IsPrime 17 := isPrime_of_noOddDiv_sqrt 17 1 (by decide) (by decide) (by decide) (by decide)
  have hp23 : IsPrime 23 := isPrime_of_noOddDiv_sqrt 23 1 (by decide) (by decide) (by decide) (by decide)
  have hp29 : IsPrime 29 := isPrime_of_noOddDiv_sqrt 29 2 (by decide) (by decide) (by decide) (by decide)
  have hp47 : IsPrime 47 := isPrime_of_noOddDiv_sqrt 47 2 (by decide) (by decide) (by decide) (by decide)
  have hp2521 : IsPrime 2521 := isPrime_of_noOddDiv_sqrt 2521 24 (by decide) (by decide) (by decide) (by decide)
  have hp8761 : IsPrime 8761 := isPrime_of_noOddDiv_sqrt 8761 46 (by decide) (by decide) (by decide) (by decide)
  have h2521 : QleastSquareTypeII 2521 := by
    intro ell ⟨hell_p, hell3, _, hell_nqr⟩ hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hn11 : ¬ IsQR 2521 11 := not_isQR_of_reciprocity_bool 2521 11 hp2521 (by decide) hp11 (by decide) (by decide) (by decide) (by decide)
    have hell_le11 : ell ≤ 11 := by
      by_cases hgt : 11 < ell
      · exact absurd (hell_min 11 (by decide) hgt) hn11
      · omega
    have hell_eq : ell = 11 := by
      by_cases hlt : ell < 11
      · exfalso
        rcases odd_prime_lt_11_cases ell hell_p hell3 hlt with rfl | rfl | rfl
        · exact hell_nqr ⟨123, by decide, by decide⟩
        · exact hell_nqr ⟨643, by decide, by decide⟩
        · exact hell_nqr ⟨668, by decide, by decide⟩
      · omega
    subst hell_eq
    have hn29 : ¬ IsQR 2521 29 := not_isQR_of_reciprocity_bool 2521 29 hp2521 (by decide) hp29 (by decide) (by decide) (by decide) (by decide)
    have hn23 : ¬ IsQR 2521 23 := not_isQR_of_reciprocity_bool 2521 23 hp2521 (by decide) hp23 (by decide) (by decide) (by decide) (by decide)
    have he1 : IsGpEdgeTypeII 2521 11 29 :=
      (gp_edge_type2_iff_local_odd_root 2521 11 29 hp2521 (by decide) (by decide) hp29 (by decide) (by decide) hn29 (fun t => hCfail 11 t hCell)).mpr
        ⟨25, by decide, by decide, by decide, by decide, by decide⟩
    have hC29 : C 29 := hCclosed 11 29 hCell he1
    have he2 : IsGpEdgeTypeII 2521 29 23 :=
      (gp_edge_type2_iff_local_odd_root 2521 29 23 hp2521 (by decide) (by decide) hp23 (by decide) (by decide) hn23 (fun t => hCfail 29 t hC29)).mpr
        ⟨9, by decide, by decide, by decide, by decide, by decide⟩
    have hC23 : C 23 := hCclosed 29 23 hC29 he2
    exact hCfail 23 1 hC23 ⟨by decide, by decide, by decide⟩ ⟨8, by decide, ⟨50562, by decide⟩, by decide⟩
  have h8761 : QleastSquareTypeII 8761 := by
    intro ell ⟨hell_p, hell3, _, hell_nqr⟩ hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hn17 : ¬ IsQR 8761 17 := not_isQR_of_reciprocity_bool 8761 17 hp8761 (by decide) hp17 (by decide) (by decide) (by decide) (by decide)
    have hell_le17 : ell ≤ 17 := by
      by_cases hgt : 17 < ell
      · exact absurd (hell_min 17 (by decide) hgt) hn17
      · omega
    have hell_eq : ell = 17 := by
      by_cases hlt : ell < 17
      · exfalso
        rcases odd_prime_lt_17_cases ell hell_p hell3 hlt with rfl | rfl | rfl | rfl | rfl
        · exact hell_nqr ⟨1771, by decide, by decide⟩
        · exact hell_nqr ⟨408, by decide, by decide⟩
        · exact hell_nqr ⟨2120, by decide, by decide⟩
        · exact hell_nqr ⟨577, by decide, by decide⟩
        · exact hell_nqr ⟨3237, by decide, by decide⟩
      · omega
    subst hell_eq
    have hn47 : ¬ IsQR 8761 47 := not_isQR_of_reciprocity_bool 8761 47 hp8761 (by decide) hp47 (by decide) (by decide) (by decide) (by decide)
    have hn23 : ¬ IsQR 8761 23 := not_isQR_of_reciprocity_bool 8761 23 hp8761 (by decide) hp23 (by decide) (by decide) (by decide) (by decide)
    have he1 : IsGpEdgeTypeII 8761 17 47 :=
      (gp_edge_type2_iff_local_odd_root 8761 17 47 hp8761 (by decide) (by decide) hp47 (by decide) (by decide) hn47 (fun t => hCfail 17 t hCell)).mpr
        ⟨17, by decide, by decide, by decide, by decide, by decide⟩
    have hC47 : C 47 := hCclosed 17 47 hCell he1
    have he2 : IsGpEdgeTypeII 8761 47 23 :=
      (gp_edge_type2_iff_local_odd_root 8761 47 23 hp8761 (by decide) (by decide) hp23 (by decide) (by decide) hn23 (fun t => hCfail 47 t hC47)).mpr
        ⟨5, by decide, by decide, by decide, by decide, by decide⟩
    have hC23 : C 23 := hCclosed 47 23 hC47 he2
    exact hCfail 23 1 hC23 ⟨by decide, by decide, by decide⟩ ⟨12, by decide, ⟨401868, by decide⟩, by decide⟩
  exact ⟨h2521, QleastSquareTypeII_implies_QleastSquare 2521 h2521,
         h8761, QleastSquareTypeII_implies_QleastSquare 8761 h8761⟩

/-- Theorem 19: Formal Closure of `p = 21121` and `p = 31249` (`QleastSquareTypeII` & `QleastSquare`)
    via 1-Step Local-Root Forced Chains (`17 -> 53` and `17 -> 47`), completing all 4 exceptions of `>>11`–`>>15`! -/
theorem QleastSquareTypeII_21121_and_31249 :
    QleastSquareTypeII 21121 ∧ QleastSquare 21121 ∧
    QleastSquareTypeII 31249 ∧ QleastSquare 31249 := by
  have hp17 : IsPrime 17 := isPrime_of_noOddDiv_sqrt 17 1 (by decide) (by decide) (by decide) (by decide)
  have hp47 : IsPrime 47 := isPrime_of_noOddDiv_sqrt 47 2 (by decide) (by decide) (by decide) (by decide)
  have hp53 : IsPrime 53 := isPrime_of_noOddDiv_sqrt 53 3 (by decide) (by decide) (by decide) (by decide)
  have hp21121 : IsPrime 21121 := isPrime_of_noOddDiv_sqrt 21121 72 (by decide) (by decide) (by decide) (by decide)
  have hp31249 : IsPrime 31249 := isPrime_of_noOddDiv_sqrt 31249 88 (by decide) (by decide) (by decide) (by decide)
  have h21121 : QleastSquareTypeII 21121 := by
    intro ell ⟨hell_p, hell3, _, hell_nqr⟩ hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hn17 : ¬ IsQR 21121 17 := not_isQR_of_reciprocity_bool 21121 17 hp21121 (by decide) hp17 (by decide) (by decide) (by decide) (by decide)
    have hell_le17 : ell ≤ 17 := by
      by_cases hgt : 17 < ell
      · exact absurd (hell_min 17 (by decide) hgt) hn17
      · omega
    have hell_eq : ell = 17 := by
      by_cases hlt : ell < 17
      · exfalso
        rcases odd_prime_lt_17_cases ell hell_p hell3 hlt with rfl | rfl | rfl | rfl | rfl
        · exact hell_nqr ⟨524, by decide, by decide⟩
        · exact hell_nqr ⟨10398, by decide, by decide⟩
        · exact hell_nqr ⟨436, by decide, by decide⟩
        · exact hell_nqr ⟨9650, by decide, by decide⟩
        · exact hell_nqr ⟨1966, by decide, by decide⟩
      · omega
    subst hell_eq
    have hn53 : ¬ IsQR 21121 53 := not_isQR_of_reciprocity_bool 21121 53 hp21121 (by decide) hp53 (by decide) (by decide) (by decide) (by decide)
    have he1 : IsGpEdgeTypeII 21121 17 53 :=
      (gp_edge_type2_iff_local_odd_root 21121 17 53 hp21121 (by decide) (by decide) hp53 (by decide) (by decide) hn53 (fun t => hCfail 17 t hCell)).mpr
        ⟨27, by decide, by decide, by decide, by decide, by decide⟩
    have hC53 : C 53 := hCclosed 17 53 hCell he1
    exact hCfail 53 1 hC53 ⟨by decide, by decide, by decide⟩ ⟨245, by decide, ⟨115520, by decide⟩, by decide⟩
  have h31249 : QleastSquareTypeII 31249 := by
    intro ell ⟨hell_p, hell3, _, hell_nqr⟩ hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hn17 : ¬ IsQR 31249 17 := not_isQR_of_reciprocity_bool 31249 17 hp31249 (by decide) hp17 (by decide) (by decide) (by decide) (by decide)
    have hell_le17 : ell ≤ 17 := by
      by_cases hgt : 17 < ell
      · exact absurd (hell_min 17 (by decide) hgt) hn17
      · omega
    have hell_eq : ell = 17 := by
      by_cases hlt : ell < 17
      · exfalso
        rcases odd_prime_lt_17_cases ell hell_p hell3 hlt with rfl | rfl | rfl | rfl | rfl
        · exact hell_nqr ⟨8757, by decide, by decide⟩
        · exact hell_nqr ⟨7768, by decide, by decide⟩
        · exact hell_nqr ⟨8210, by decide, by decide⟩
        · exact hell_nqr ⟨1479, by decide, by decide⟩
        · exact hell_nqr ⟨7630, by decide, by decide⟩
      · omega
    subst hell_eq
    have hn47 : ¬ IsQR 31249 47 := not_isQR_of_reciprocity_bool 31249 47 hp31249 (by decide) hp47 (by decide) (by decide) (by decide) (by decide)
    have he1 : IsGpEdgeTypeII 31249 17 47 :=
      (gp_edge_type2_iff_local_odd_root 31249 17 47 hp31249 (by decide) (by decide) hp47 (by decide) (by decide) hn47 (fun t => hCfail 17 t hCell)).mpr
        ⟨5, by decide, by decide, by decide, by decide, by decide⟩
    have hC47 : C 47 := hCclosed 17 47 hCell he1
    exact hCfail 47 1 hC47 ⟨by decide, by decide, by decide⟩ ⟨72, by decide, ⟨850208, by decide⟩, by decide⟩
  exact ⟨h21121, QleastSquareTypeII_implies_QleastSquare 21121 h21121,
         h31249, QleastSquareTypeII_implies_QleastSquare 31249 h31249⟩

/-! ### Section 5: Automatic-Divisor Universal Sink Machine & Multi-Root Unconditional `QleastSquareTypeII` Theorems -/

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

/-- Theorem 21: Pure-`Init` Universal Type II Sink Theorem at `q = 23, t = 1` (`c = 23`, ZERO Mathlib!) —
    For EVERY hard prime `p > 23` with `¬ IsQR p 23`, if ANY ONE of:
      (a) `p % 16 = 9` (covers ALL 11/11 QNR classes mod 23!),
      (b) `p % 23 ≠ 5 ∧ p % 23 ≠ 14` (covers 9/11 QNR classes for ALL hard primes!), or
      (c) `p % 9 = 4 ∧ p % 23 = 14` (covers class `14` via `18 | x_1`, `d = 54`)
    holds (covering 1,488 / 1,584 = 93.9% of all hard primes with `(23/p) = -1`),
    then `GpSourceSuccessTypeII p 23 1` holds unconditionally! -/
theorem vertex23_type2_universal_sink (p : Nat) (hp : IsPrime p) (hh : IsHardMod840 p)
    (hp_gt : 23 < p) (hnqr23 : ¬ IsQR p 23)
    (hcond : p % 16 = 9 ∨ (p % 23 ≠ 5 ∧ p % 23 ≠ 14) ∨ (p % 9 = 4 ∧ p % 23 = 14)) :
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
  · rcases hcond with h16 | ⟨hn5, _⟩ | ⟨_, h14'⟩
    · have hg12 : 12 ∣ (p + sigma4 23 * 23 * 1 * 1) / 4 := by
        rw [hsig23]; exact div4_dvd12_of_mod16_mod3 p h16 hp3
      exact (auto_divisor_sink_sound p 23 1 12 16 hp4 (by decide) (by decide) (by decide) hg12 ⟨9, by decide⟩).1
        (by rw [hsig23]; exact add_k_mod23_zero p 5 64 (by decide) h5 (by decide))
    · exact absurd h5 hn5
    · rw [h5] at h14'; contradiction
  · exact (auto_divisor_sink_sound p 23 1 6 4 hp4 (by decide) (by decide) (by decide) hg6 ⟨9, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 7 16 (by decide) h7 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 9 hp4 (by decide) (by decide) (by decide) hg6 ⟨4, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 10 36 (by decide) h10 (by decide))
  · exact (auto_divisor_sink_sound p 23 1 6 3 hp4 (by decide) (by decide) (by decide) hg6 ⟨12, by decide⟩).1
      (by rw [hsig23]; exact add_k_mod23_zero p 11 12 (by decide) h11 (by decide))
  · rcases hcond with h16 | ⟨_, hn14⟩ | ⟨hp9_4, _⟩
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

/-- Theorem 22: Unconditional Pure-`Init` `QleastSquareTypeII` (and `QleastSquare`) Theorem for the
    Dominant Root-Failing Class `ell = 17` (which accounts for 4,575 / 7,209 = 63.5% of all root-failing primes <= 5e7!)
    across 4 Forced-Edge Relay Paths into Universal Sink `23`:
      - `17 -> 47 -> 23` (`¬ IsQR p 47`, valid for `p >= 34426`),
      - `17 -> 59 -> 23` (`¬ IsQR p 59`, valid for `p >= 55234`),
      - `17 -> 37 -> 31 -> 23` (`¬ IsQR p 37 ∧ ¬ IsQR p 31`, valid for `p >= 31118`),
      - `17 -> 53 -> 47 -> 23` (`¬ IsQR p 53 ∧ ¬ IsQR p 47`, valid for `p >= 107326`). -/
theorem root17_multi_relay_QleastSquareTypeII (p : Nat)
    (hp : IsPrime p) (hh : IsHardMod840 p)
    (h17_v : IsGpVertex p 17) (h17_min : ∀ m : Nat, 1 ≤ m → m < 17 → IsQR p m)
    (hnqr23 : ¬ IsQR p 23)
    (hsink23 : p % 16 = 9 ∨ (p % 23 ≠ 5 ∧ p % 23 ≠ 14) ∨ (p % 9 = 4 ∧ p % 23 = 14))
    (hrelay :
      (34426 ≤ p ∧ ¬ IsQR p 47) ∨
      (55234 ≤ p ∧ ¬ IsQR p 59) ∨
      (31118 ≤ p ∧ ¬ IsQR p 37 ∧ ¬ IsQR p 31) ∨
      (107326 ≤ p ∧ ¬ IsQR p 53 ∧ ¬ IsQR p 47)) :
    QleastSquareTypeII p ∧ QleastSquare p := by
  have hp4 : p % 4 = 1 := by have := (hard_mod840_local_residues p hh).1; omega
  have hp23 : IsPrime 23 := isPrime_of_noOddDiv_sqrt 23 1 (by decide) (by decide) (by decide) (by decide)
  have hp31 : IsPrime 31 := isPrime_of_noOddDiv_sqrt 31 2 (by decide) (by decide) (by decide) (by decide)
  have hp37 : IsPrime 37 := isPrime_of_noOddDiv_sqrt 37 2 (by decide) (by decide) (by decide) (by decide)
  have hp47 : IsPrime 47 := isPrime_of_noOddDiv_sqrt 47 2 (by decide) (by decide) (by decide) (by decide)
  have hp53 : IsPrime 53 := isPrime_of_noOddDiv_sqrt 53 3 (by decide) (by decide) (by decide) (by decide)
  have hp59 : IsPrime 59 := isPrime_of_noOddDiv_sqrt 59 3 (by decide) (by decide) (by decide) (by decide)
  have hmain : QleastSquareTypeII p := by
    intro ell hell_v hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hell_eq : ell = 17 := by
      by_cases hlt : ell < 17
      · exact absurd (h17_min ell (by have := hell_v.2.1; omega) hlt) hell_v.2.2.2
      · by_cases hgt : 17 < ell
        · exact absurd (hell_min 17 (by decide) hgt) h17_v.2.2.2
        · omega
    subst hell_eq
    have hge_p : 31118 ≤ p := by rcases hrelay with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hC23 : C 23 := by
      rcases hrelay with ⟨hp_ge, hn47⟩ | ⟨hp_ge, hn59⟩ | ⟨hp_ge, hn37, hn31⟩ | ⟨hp_ge, hn53, hn47⟩
      · have he1 : IsGpEdgeTypeII p 17 47 :=
          (parallax_forced_edge_Tq_plus_2_init p 17 47 hp hp4 (by decide) hp47 (by decide) (by omega) hn47
            (by decide)
            (not_isQR_of_bool_false 47 (47 - (sigma4 17 * 17) % 47) hp47 (by decide) (by decide) (by decide))
            (by rw [show sigma4 17 = 3 from rfl]; omega)).1 (fun t => hCfail 17 t hCell)
        have hC47 : C 47 := hCclosed 17 47 hCell he1
        have he2 : IsGpEdgeTypeII p 47 23 :=
          (parallax_forced_edge_Tq_plus_2_init p 47 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 47 * 47) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 47 = 1 from rfl]; omega)).1 (fun t => hCfail 47 t hC47)
        exact hCclosed 47 23 hC47 he2
      · have he1 : IsGpEdgeTypeII p 17 59 :=
          (parallax_forced_edge_Tq_plus_2_init p 17 59 hp hp4 (by decide) hp59 (by decide) (by omega) hn59
            (by decide)
            (not_isQR_of_bool_false 59 (59 - (sigma4 17 * 17) % 59) hp59 (by decide) (by decide) (by decide))
            (by rw [show sigma4 17 = 3 from rfl]; omega)).1 (fun t => hCfail 17 t hCell)
        have hC59 : C 59 := hCclosed 17 59 hCell he1
        have he2 : IsGpEdgeTypeII p 59 23 :=
          (parallax_forced_edge_Tq_plus_2_init p 59 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 59 * 59) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 59 = 1 from rfl]; omega)).1 (fun t => hCfail 59 t hC59)
        exact hCclosed 59 23 hC59 he2
      · have he1 : IsGpEdgeTypeII p 17 37 :=
          (parallax_forced_edge_Tq_plus_2_init p 17 37 hp hp4 (by decide) hp37 (by decide) (by omega) hn37
            (by decide)
            (not_isQR_of_bool_false 37 (37 - (sigma4 17 * 17) % 37) hp37 (by decide) (by decide) (by decide))
            (by rw [show sigma4 17 = 3 from rfl]; omega)).1 (fun t => hCfail 17 t hCell)
        have hC37 : C 37 := hCclosed 17 37 hCell he1
        have he2 : IsGpEdgeTypeII p 37 31 :=
          (parallax_forced_edge_Tq_plus_2_init p 37 31 hp hp4 (by decide) hp31 (by decide) (by omega) hn31
            (by decide)
            (not_isQR_of_bool_false 31 (31 - (sigma4 37 * 37) % 31) hp31 (by decide) (by decide) (by decide))
            (by rw [show sigma4 37 = 3 from rfl]; omega)).1 (fun t => hCfail 37 t hC37)
        have hC31 : C 31 := hCclosed 37 31 hC37 he2
        have he3 : IsGpEdgeTypeII p 31 23 :=
          (parallax_forced_edge_Tq_plus_2_init p 31 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 31 * 31) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 31 = 1 from rfl]; omega)).1 (fun t => hCfail 31 t hC31)
        exact hCclosed 31 23 hC31 he3
      · have he1 : IsGpEdgeTypeII p 17 53 :=
          (parallax_forced_edge_Tq_plus_2_init p 17 53 hp hp4 (by decide) hp53 (by decide) (by omega) hn53
            (by decide)
            (not_isQR_of_bool_false 53 (53 - (sigma4 17 * 17) % 53) hp53 (by decide) (by decide) (by decide))
            (by rw [show sigma4 17 = 3 from rfl]; omega)).1 (fun t => hCfail 17 t hCell)
        have hC53 : C 53 := hCclosed 17 53 hCell he1
        have he2 : IsGpEdgeTypeII p 53 47 :=
          (parallax_forced_edge_Tq_plus_2_init p 53 47 hp hp4 (by decide) hp47 (by decide) (by omega) hn47
            (by decide)
            (not_isQR_of_bool_false 47 (47 - (sigma4 53 * 53) % 47) hp47 (by decide) (by decide) (by decide))
            (by rw [show sigma4 53 = 3 from rfl]; omega)).1 (fun t => hCfail 53 t hC53)
        have hC47 : C 47 := hCclosed 53 47 hC53 he2
        have he3 : IsGpEdgeTypeII p 47 23 :=
          (parallax_forced_edge_Tq_plus_2_init p 47 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 47 * 47) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 47 = 1 from rfl]; omega)).1 (fun t => hCfail 47 t hC47)
        exact hCclosed 47 23 hC47 he3
    have hsrc23 : IsGpSource p 23 1 := ⟨by decide, by decide, by rw [show sigma4 23 = 1 from rfl]; omega⟩
    exact hCfail 23 1 hC23 hsrc23 (vertex23_type2_universal_sink p hp hh (by omega) hnqr23 hsink23)
  exact ⟨hmain, QleastSquareTypeII_implies_QleastSquare p hmain⟩

/-- Theorem 23: Multi-Root Unconditional Pure-`Init` `QleastSquareTypeII` (and `QleastSquare`) Theorem
    across 9 Additional Roots `ell ∈ {11, 13, 19, 23, 29, 31, 41, 47, 59}` into Universal Sink `23`
    (with ZERO Mathlib, ZERO `p % 32 = 9` restriction, and ZERO `p % 13 = 2` restriction!). -/
theorem multi_root_relay_to_23_QleastSquareTypeII (p ell0 : Nat)
    (hp : IsPrime p) (hh : IsHardMod840 p)
    (hell0_v : IsGpVertex p ell0) (hell0_min : ∀ m : Nat, 1 ≤ m → m < ell0 → IsQR p m)
    (hnqr23 : ¬ IsQR p 23)
    (hsink23 : p % 16 = 9 ∨ (p % 23 ≠ 5 ∧ p % 23 ≠ 14) ∨ (p % 9 = 4 ∧ p % 23 = 14))
    (hbranch :
      (ell0 = 23 ∧ 24 ≤ p) ∨
      (ell0 = 13 ∧ 5734 ≤ p) ∨
      (ell0 = 29 ∧ 12790 ≤ p) ∨
      (ell0 = 31 ∧ 4558 ≤ p) ∨
      (ell0 = 41 ∧ 18082 ≤ p) ∨
      (ell0 = 47 ∧ 6910 ≤ p) ∨
      (ell0 = 59 ∧ 8674 ≤ p) ∨
      (ell0 = 11 ∧ ((12790 ≤ p ∧ ¬ IsQR p 29) ∨ (18082 ≤ p ∧ ¬ IsQR p 41))) ∨
      (ell0 = 19 ∧ ((5327 ≤ p ∧ ¬ IsQR p 31) ∨ (18082 ≤ p ∧ ¬ IsQR p 41) ∨ (20578 ≤ p ∧ ¬ IsQR p 59)))) :
    QleastSquareTypeII p ∧ QleastSquare p := by
  have hp4 : p % 4 = 1 := by have := (hard_mod840_local_residues p hh).1; omega
  have hp23 : IsPrime 23 := isPrime_of_noOddDiv_sqrt 23 1 (by decide) (by decide) (by decide) (by decide)
  have hp29 : IsPrime 29 := isPrime_of_noOddDiv_sqrt 29 2 (by decide) (by decide) (by decide) (by decide)
  have hp31 : IsPrime 31 := isPrime_of_noOddDiv_sqrt 31 2 (by decide) (by decide) (by decide) (by decide)
  have hp41 : IsPrime 41 := isPrime_of_noOddDiv_sqrt 41 2 (by decide) (by decide) (by decide) (by decide)
  have hp59 : IsPrime 59 := isPrime_of_noOddDiv_sqrt 59 3 (by decide) (by decide) (by decide) (by decide)
  have hmain : QleastSquareTypeII p := by
    intro ell hell_v hell_min ⟨C, _, hCell, hCfail, hCclosed⟩
    have hell_eq : ell = ell0 := by
      by_cases hlt : ell < ell0
      · exact absurd (hell0_min ell (by have := hell_v.2.1; omega) hlt) hell_v.2.2.2
      · by_cases hgt : ell0 < ell
        · exact absurd (hell_min ell0 (by have := hell0_v.2.1; omega) hgt) hell0_v.2.2.2
        · omega
    subst hell_eq
    have hp_gt23 : 23 < p := by
      rcases hbranch with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
    have hC23 : C 23 := by
      rcases hbranch with ⟨rfl, _⟩ | ⟨rfl, hp_ge⟩ | ⟨rfl, hp_ge⟩ | ⟨rfl, hp_ge⟩ |
        ⟨rfl, hp_ge⟩ | ⟨rfl, hp_ge⟩ | ⟨rfl, hp_ge⟩ | ⟨rfl, h11_sub⟩ | ⟨rfl, h19_sub⟩
      · exact hCell
      · exact hCclosed 13 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 13 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 13 * 13) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 13 = 3 from rfl]; omega)).1 (fun t => hCfail 13 t hCell))
      · exact hCclosed 29 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 29 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 29 * 29) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 29 = 3 from rfl]; omega)).1 (fun t => hCfail 29 t hCell))
      · exact hCclosed 31 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 31 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 31 * 31) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 31 = 1 from rfl]; omega)).1 (fun t => hCfail 31 t hCell))
      · exact hCclosed 41 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 41 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 41 * 41) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 41 = 3 from rfl]; omega)).1 (fun t => hCfail 41 t hCell))
      · exact hCclosed 47 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 47 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 47 * 47) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 47 = 1 from rfl]; omega)).1 (fun t => hCfail 47 t hCell))
      · exact hCclosed 59 23 hCell
          ((parallax_forced_edge_Tq_plus_2_init p 59 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
            (by decide)
            (not_isQR_of_bool_false 23 (23 - (sigma4 59 * 59) % 23) hp23 (by decide) (by decide) (by decide))
            (by rw [show sigma4 59 = 1 from rfl]; omega)).1 (fun t => hCfail 59 t hCell))
      · rcases h11_sub with ⟨hp_ge, hn29⟩ | ⟨hp_ge, hn41⟩
        · have hC29 : C 29 := hCclosed 11 29 hCell
            ((parallax_forced_edge_Tq_plus_2_init p 11 29 hp hp4 (by decide) hp29 (by decide) (by omega) hn29
              (by decide)
              (not_isQR_of_bool_false 29 (29 - (sigma4 11 * 11) % 29) hp29 (by decide) (by decide) (by decide))
              (by rw [show sigma4 11 = 1 from rfl]; omega)).1 (fun t => hCfail 11 t hCell))
          exact hCclosed 29 23 hC29
            ((parallax_forced_edge_Tq_plus_2_init p 29 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
              (by decide)
              (not_isQR_of_bool_false 23 (23 - (sigma4 29 * 29) % 23) hp23 (by decide) (by decide) (by decide))
              (by rw [show sigma4 29 = 3 from rfl]; omega)).1 (fun t => hCfail 29 t hC29))
        · have hC41 : C 41 := hCclosed 11 41 hCell
            ((parallax_forced_edge_Tq_plus_2_init p 11 41 hp hp4 (by decide) hp41 (by decide) (by omega) hn41
              (by decide)
              (not_isQR_of_bool_false 41 (41 - (sigma4 11 * 11) % 41) hp41 (by decide) (by decide) (by decide))
              (by rw [show sigma4 11 = 1 from rfl]; omega)).1 (fun t => hCfail 11 t hCell))
          exact hCclosed 41 23 hC41
            ((parallax_forced_edge_Tq_plus_2_init p 41 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
              (by decide)
              (not_isQR_of_bool_false 23 (23 - (sigma4 41 * 41) % 23) hp23 (by decide) (by decide) (by decide))
              (by rw [show sigma4 41 = 3 from rfl]; omega)).1 (fun t => hCfail 41 t hC41))
      · rcases h19_sub with ⟨hp_ge, hn31⟩ | ⟨hp_ge, hn41⟩ | ⟨hp_ge, hn59⟩
        · have hC31 : C 31 := hCclosed 19 31 hCell
            ((parallax_forced_edge_Tq_plus_2_init p 19 31 hp hp4 (by decide) hp31 (by decide) (by omega) hn31
              (by decide)
              (not_isQR_of_bool_false 31 (31 - (sigma4 19 * 19) % 31) hp31 (by decide) (by decide) (by decide))
              (by rw [show sigma4 19 = 1 from rfl]; omega)).1 (fun t => hCfail 19 t hCell))
          exact hCclosed 31 23 hC31
            ((parallax_forced_edge_Tq_plus_2_init p 31 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
              (by decide)
              (not_isQR_of_bool_false 23 (23 - (sigma4 31 * 31) % 23) hp23 (by decide) (by decide) (by decide))
              (by rw [show sigma4 31 = 1 from rfl]; omega)).1 (fun t => hCfail 31 t hC31))
        · have hC41 : C 41 := hCclosed 19 41 hCell
            ((parallax_forced_edge_Tq_plus_2_init p 19 41 hp hp4 (by decide) hp41 (by decide) (by omega) hn41
              (by decide)
              (not_isQR_of_bool_false 41 (41 - (sigma4 19 * 19) % 41) hp41 (by decide) (by decide) (by decide))
              (by rw [show sigma4 19 = 1 from rfl]; omega)).1 (fun t => hCfail 19 t hCell))
          exact hCclosed 41 23 hC41
            ((parallax_forced_edge_Tq_plus_2_init p 41 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
              (by decide)
              (not_isQR_of_bool_false 23 (23 - (sigma4 41 * 41) % 23) hp23 (by decide) (by decide) (by decide))
              (by rw [show sigma4 41 = 3 from rfl]; omega)).1 (fun t => hCfail 41 t hC41))
        · have hC59 : C 59 := hCclosed 19 59 hCell
            ((parallax_forced_edge_Tq_plus_2_init p 19 59 hp hp4 (by decide) hp59 (by decide) (by omega) hn59
              (by decide)
              (not_isQR_of_bool_false 59 (59 - (sigma4 19 * 19) % 59) hp59 (by decide) (by decide) (by decide))
              (by rw [show sigma4 19 = 1 from rfl]; omega)).1 (fun t => hCfail 19 t hCell))
          exact hCclosed 59 23 hC59
            ((parallax_forced_edge_Tq_plus_2_init p 59 23 hp hp4 (by decide) hp23 (by decide) (by omega) hnqr23
              (by decide)
              (not_isQR_of_bool_false 23 (23 - (sigma4 59 * 59) % 23) hp23 (by decide) (by decide) (by decide))
              (by rw [show sigma4 59 = 1 from rfl]; omega)).1 (fun t => hCfail 59 t hC59))
    have hsrc23 : IsGpSource p 23 1 := ⟨by decide, by decide, by rw [show sigma4 23 = 1 from rfl]; omega⟩
    exact hCfail 23 1 hC23 hsrc23 (vertex23_type2_universal_sink p hp hh hp_gt23 hnqr23 hsink23)
  exact ⟨hmain, QleastSquareTypeII_implies_QleastSquare p hmain⟩

/-! ### Axiom Verification for All 23 Main Theorems -/
#print axioms es_all_iff_hard_primes_init
#print axioms prime_mod8_one_exists_odd_prime_qnr
#print axioms es_of_mod11_seven_eight_ten
#print axioms es_all_iff_hard_mod840_and_mod11
#print axioms es_of_dual_J_d
#print axioms es_of_p_plus_4m2_div
#print axioms es_of_p_plus_4_div_mod4_three
#print axioms type2_odd_shift_iff_dual_J_d
#print axioms dual_J_d_conjugate_symmetry
#print axioms hard_prime_no_dual_J_1_2_4
#print axioms type2_hard_universal_bound_11c
#print axioms type2_hard_mod11_bound_19c
#print axioms QleastSquareTypeII_implies_QleastSquare
#print axioms es_all_of_Qleast_square_type2_sharp
#print axioms euler_criterion_and_gauss_lemma_init
#print axioms first_supplementary_and_nonqr_mul_init
#print axioms quadratic_reciprocity_init
#print axioms dual_J_square_auto_gp_vertex
#print axioms gp_edge_type2_iff_local_odd_root
#print axioms gp_edge_iff_local_odd_root
#print axioms parallax_forced_edge_Tq_plus_2_init
#print axioms QleastSquareTypeII_2521_and_8761
#print axioms QleastSquareTypeII_21121_and_31249
#print axioms auto_divisor_sink_sound
#print axioms vertex23_type2_universal_sink
#print axioms root17_multi_relay_QleastSquareTypeII
#print axioms multi_root_relay_to_23_QleastSquareTypeII
