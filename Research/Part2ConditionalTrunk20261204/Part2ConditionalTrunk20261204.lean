/-
  Part2ConditionalTrunk20261204.lean
  Standalone Lean 4 (v4.34.0, pure Init, zero external imports, no sorry/admit/axiom/unsafe/native_decide)
  Addressing Outcasts Erdős–Straus Part 2 (`6795df6a-7582-404c-9cb2-bec42557c5ce`) Open Questions >>3 Q1, Q3, Q4:

    Section 1 (Self-Contained Reduction from All `n >= 2` to Mod-840 Hard Primes in Pure `Init`):
      1. `es_mul_right` (`ES d -> 0 < m -> ES (d * m)`)
      2. `exists_prime_factor_of_ge_two` (`2 <= n -> exists p, IsPrime p /\ p | n`)
      3. `es_of_not_hard_prime` (Mordell / Dahan explicit witnesses outside the 6 mod-840 classes)
      4. `es_all_iff_hard_primes_init` (`(forall n >= 2, ES n) <-> (forall hard prime p, ES p)`)

    Section 2 (Unconditional Existence of Odd Prime Non-Residue `ell(p) < p` for `p ≡ 1 (mod 8)`):
      5. `involution_even_forces_second_fixed` (constructive finite involution-parity lemma)
      6. `prime_mod4_one_neg_one_is_qr` (`IsPrime p -> p % 4 = 1 -> IsQR p (p - 1)`)
      7. `prime_mod8_one_fourth_root_neg_one` (`IsPrime p -> p % 8 = 1 -> exists zeta, (zeta^4 + 1) % p = 0`)
      8. `prime_mod8_one_two_is_qr` (`IsPrime p -> p % 8 = 1 -> IsQR p 2`, via `(z - z^3)^2 - 2 = (z^2 - 2)(z^4 + 1)`)
      9. `prime_mod8_one_exists_odd_prime_qnr` (every prime `p ≡ 1 (mod 8)` has a least QNR `ell`, with `IsPrime ell /\ 3 <= ell /\ ell < p`)

    Section 3 (Graph `G_p`, Two-Branch Soundness, `Qleast-square`, and the 4-Step Weakening Hierarchy):
      10. `two_branch_sq_sound` (`d | x^2` with `(d + x) % c = 0` or `(d + p*x) % c = 0` implies `ES p`)
      11. `gp_failed_edges_stay_in_Vp` (every non-residue prime factor `r | (p+c)/4` for `c < 3p` lies in `V_p`)
      12. `Qleast_square_implies_any_vertex` (`QleastSquare p -> H_Gp_any_vertex p`: edge-closure & root-reachability drop out for existence)
      13. `es_all_of_Qleast_square` (`(forall hard prime p, QleastSquare p) -> forall n >= 2, ES n`)

    Section 4 (Exact Mirror `(L, u)` Equivalence, Dahan Type II Completeness, Dual-Multiplier Law, & Twin-Branch Coincidence):
      14. `twin_form2_dual_multipliers_identity` (`(4*K*L*u - 1)*(4*K*L*v - 1) = 4*K*L^2*p + 1`)
      15. `dahan_type2_complete_coprime` (completeness of coprime Dahan Type II witness `(a, u) = (L, u)`)
      16. `es_prime_iff_mirror_LU` (`ES p <-> H_mirror_LU p` for every odd prime `p`, completing the 4-level chain)
      17. `twin_branch_coincidence` (when `4*s*t | p - 1`, a single `d | s*p + t` with `4*s*t | d + 1` yields BOTH Type I and Type II)

    Section 5 (Falsification Certificates for `H_win3_comp` & QR-Prime Rescue Witness on `#181`):
      18. `counterexample_3361_H_win3_comp` (`p = 3361` falsifies `1 <= c <= 3*floor(p^(1/3))` & `s*t <= ceil(log2 p)`, solved at `au = 5`)
      19. `counterexample_76441_H_win3_comp` (`p = 76441` falsifies `1 <= c <= 3*floor(p^(1/3))` & `s*t <= ceil(log2 p)`, solved at `au = 3`)
      20. `witness_181_qr_prime_and_coincidence` (`#181-3` solved at `tau=1, st=13` by QR prime `b = 331`, plus dual Type I/II witnesses on `#181`)
-/

/-! ### Core Definitions & Bounded Combinators -/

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

/-- Bounded boolean counter on `0 .. n-1`. -/
def countLt (n : Nat) (P : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => countLt n' P + (if P n' then 1 else 0)

/-- Bounded existential boolean check on `0 .. n-1`. -/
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

/-! ### Section 1: Self-Contained Reduction from All `n >= 2` to Mod-840 Hard Primes -/

/-- Theorem 1: Scaling an `ES d` solution by `m > 0` yields an `ES (d * m)` solution. -/
theorem es_mul_right (d m : Nat) (hd : ES d) (hm : 0 < m) : ES (d * m) := by
  rcases hd with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨x * m, y * m, z * m, Nat.mul_pos hx hm, Nat.mul_pos hy hm, Nat.mul_pos hz hm, ?_⟩
  have hl : 4 * (x * m) * (y * m) * (z * m) = (4 * x * y * z) * (m * m * m) := by ac_rfl
  have hr : (d * m) * ((x * m) * (y * m) + (x * m) * (z * m) + (y * m) * (z * m)) =
      (d * (x * y + x * z + y * z)) * (m * m * m) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  rw [hl, hr, heq]

/-- Smallest divisor `>= k` search. -/
def minDivFrom (n k fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if k ∣ n then k else minDivFrom n (k + 1) fuel'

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

/-- Theorem 2: Every integer `n >= 2` has a prime factor (`IsPrime p /\ p | n`). -/
theorem exists_prime_factor_of_ge_two (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  refine ⟨minDivFrom n 2 n, ?_⟩
  apply minDivFrom_spec n 2 n (by decide) hn (by omega)
  intro _ _ hdlt
  omega

/-- Dahan / Mordell Type II witness soundness (`s * t = a * n + u`, `s + 1 = 4 * a * u * v`). -/
theorem es_of_dahan_witness (n a u s t v : Nat)
    (hn : 0 < n) (ha : 0 < a) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
    (hst : s * t = a * n + u) (hs1 : s + 1 = 4 * a * u * v) :
    ES n := by
  let x := u * v * t
  let y := a * u * v * n
  let z := a * v * t * n
  have hx : 0 < x := Nat.mul_pos (Nat.mul_pos hu hv) ht
  have hy : 0 < y := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hu) hv) hn
  have hz : 0 < z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hv) ht) hn
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hl : 4 * x * y * z = ((4 * a * u * v) * t) * (a * u * v * v * t * n * n) := by
    dsimp only [x, y, z]; ac_rfl
  have hr : n * (x * y + x * z + y * z) =
      (u + t + a * n) * (a * u * v * v * t * n * n) := by
    dsimp only [x, y, z]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; ac_rfl
  have hmid : (4 * a * u * v) * t = u + t + a * n := by
    rw [← hs1, Nat.add_mul, Nat.one_mul, hst]; omega
  rw [hl, hr, hmid]

/-- Exhaustive mod-840 residue classification (18 branches: small-prime multiples, covered classes, or 6 hard classes). -/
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
    rintro ⟨j, hj1, hj2, _⟩
    omega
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

/-- Theorem 3: Every prime `p` outside the 6 hard classes modulo 840 satisfies `ES p`. -/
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
  · have hd2 : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases hp.2 2 hd2 with h | h
    · omega
    · subst h; exact ⟨1, 2, 2, by decide, by decide, by decide, by decide⟩
  · have hd3 : 3 ∣ p := ⟨p / 3, by omega⟩
    rcases hp.2 3 hd3 with h | h
    · omega
    · subst h; exact ⟨1, 6, 6, by decide, by decide, by decide, by decide⟩
  · have hd5 : 5 ∣ p := ⟨p / 5, by omega⟩
    rcases hp.2 5 hd5 with h | h
    · omega
    · subst h; exact ⟨2, 5, 10, by decide, by decide, by decide, by decide⟩
  · have hd7 : 7 ∣ p := ⟨p / 7, by omega⟩
    rcases hp.2 7 hd7 with h | h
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
      rw [hsub]
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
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
      rw [h12]
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    rw [hl, hr, hm8]
  · exact es_of_dahan_witness p 1 1 3 ((p + 1) / 3) 1 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 2 1 15 ((2 * p + 1) / 15) 2 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 2 15 ((p + 2) / 15) 2 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 2 1 7 ((2 * p + 1) / 7) 1 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 2 7 ((p + 2) / 7) 1 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact es_of_dahan_witness p 1 1 7 ((p + 1) / 7) 2 hp0
      (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  · exact absurd (Or.inl hr1) hnh
  · exact absurd (Or.inr (Or.inl hr121)) hnh
  · exact absurd (Or.inr (Or.inr (Or.inl hr169))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hr289)))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr361))))) hnh
  · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr529))))) hnh

/-- Theorem 4: `ES n` holds for all `n >= 2` iff `ES p` holds for all hard primes `p`. -/
theorem es_all_iff_hard_primes_init :
    (∀ n : Nat, 2 ≤ n → ES n) ↔ (∀ p : Nat, IsPrime p → IsHardMod840 p → ES p) := by
  constructor
  · intro hall p hp _
    exact hall p hp.1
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
    rw [hm_eq]
    exact es_mul_right p m hesp hm_pos

/-! ### Section 2: Unconditional Existence of Odd Prime Non-Residue `ell(p) < p` for `p ≡ 1 (mod 8)` -/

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
      rw [hcg, ← heq, hQ0, hP0]
      simp
    · have hrec := ih (by omega) (fun x hx hne => hrest x (by omega) hne)
      have hn' : Q n' = P n' := hrest n' (by omega) (by omega)
      rw [hrec, hn']
      omega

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
        have := hinj j (by omega) m' (by omega) hbeq
        omega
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
                intro heq
                have := hinv z hzn hPz
                rw [heq] at this
                exact hzne this.symm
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
          · subst hxk
            cases hpk : P x <;> by_cases hlt2 : x < inv x <;> simp_all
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
                rw [hinv_eq] at hltz
                rw [← hzz] at hltz
                exact hact ⟨hPk, hltz⟩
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

/-- Theorem 5: Constructive finite involution-parity lemma on `0 .. p-1`. -/
theorem involution_even_forces_second_fixed
    (p : Nat) (P : Nat → Bool) (inv : Nat → Nat)
    (hp3 : 3 ≤ p)
    (heven : countLt p P % 2 = 0)
    (hP1 : P 1 = true)
    (hinv1 : inv 1 = 1)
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
      · rcases ih hprev with ⟨hlt, hp⟩
        exact ⟨by omega, hp⟩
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
      simp only [hpos, ↓reduceIte]
      omega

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
          · have hne1 : n' ≠ 1 := by
              intro heq; subst heq; rw [h1] at him; contradiction
            have him' := him
            rw [anyLt_iff] at him'
            rcases him' with ⟨j, hj, hbeq⟩
            rw [beq_iff_eq] at hbeq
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
        (by omega) (by simp) (by simp)
        (fun y _ hyne => by simp [hyne])
      have htot := countLt_pos_of_gt_one p
      have hbound := hle_sub p (Nat.le_refl p)
      omega
  rw [anyLt_iff] at hone_in
  rcases hone_in with ⟨j, hj, hbeq⟩
  rw [beq_iff_eq] at hbeq
  have hex : anyLt p (fun b => decide (0 < b) && ((a * b) % p == 1)) = true := by
    rw [anyLt_iff]
    refine ⟨j + 1, by omega, ?_⟩
    dsimp only [g] at hbeq
    simp [hbeq]
  rcases findLt_spec p _ hex with ⟨hlt, hprop⟩
  unfold modInv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hprop
  exact ⟨hprop.1, hlt, hprop.2⟩

/-- Uniqueness of modular inverse in `1 .. p-1`. -/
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
      | succ a' =>
        simp only [Nat.add_sub_cancel]
        simp only [Nat.mul_add, Nat.add_mul]
        omega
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
    rw [hb_eq]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [hb_eq, h1, ← hb_eq, Nat.add_sub_cancel_left, Nat.add_comm a b]

def isPosQRBool (p y : Nat) : Bool :=
  decide (0 < y) && anyLt p (fun r => decide (0 < r) && ((r * r) % p == y))

theorem isPosQRBool_iff_lower_half (p y : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1) (hyp : y < p) :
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
      rcases hR with ⟨r, hrlt, hand⟩
      exact ⟨r, by omega, hand⟩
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
          dsimp only [r']
          split
          · exact hand.2
          · next hgt =>
            have hid : r * r = (p - r) * (p - r) + (r - (p - r)) * p := by
              have hsq := diff_sq_identity (p - r) r (by omega)
              have hsum : r + (p - r) = p := by omega
              have hle : (p - r) * (p - r) ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
              rw [hsum] at hsq
              omega
            rw [hid, Nat.add_mul_mod_self_right] at hand
            exact hand.2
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
        exfalso
        rw [anyLt_iff] at hR
        rcases hR with ⟨j, hj, hbeq⟩
        have hmem : anyLt (h + 1) (fun r => decide (0 < r) && ((r * r) % p == y)) = true := by
          rw [anyLt_iff]; exact ⟨j + 1, by omega, by simp [g] at hbeq; simp [hbeq]⟩
        rw [hL] at hmem; contradiction
    | true =>
      symm
      rw [anyLt_iff] at hL ⊢
      rcases hL with ⟨r, hrlt, hand⟩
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
  rw [Nat.one_mul, Nat.mod_eq_of_lt hbp] at h1b
  exact h1b

/-- Theorem 6: First supplemental law — for prime `p ≡ 1 (mod 4)`, `p - 1` is a quadratic residue mod `p`. -/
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

/-- Theorem 7: Every prime `p ≡ 1 (mod 8)` admits `0 < zeta < p` with `(zeta^4 + 1) % p = 0`. -/
theorem prime_mod8_one_fourth_root_neg_one (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1) :
    ∃ zeta : Nat, 0 < zeta ∧ zeta < p ∧ (zeta * zeta * zeta * zeta + 1) % p = 0 := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  rcases prime_mod4_one_neg_one_is_qr p hp (by omega) with ⟨im, him_lt, him_sq⟩
  have hneg_closed : ∀ y < p, isPosQRBool p y = true → isPosQRBool p (p - y) = true := by
    intro y hyp hy
    have hy0 : 0 < y := by unfold isPosQRBool at hy; simp at hy; exact hy.1
    rcases (isPosQRBool_iff_IsQR p y hp hy0 hyp).mp hy with ⟨r, _, hrsq⟩
    rw [isPosQRBool_iff_IsQR p (p - y) hp (by omega) (by omega)]
    refine ⟨(im * r) % p, Nat.mod_lt _ (by omega), ?_⟩
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : (im * r) * (im * r) = (im * im) * (r * r) := by ac_rfl
    rw [hmul, Nat.mul_mod, him_sq, hrsq]
    rw [Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.mod_eq_of_lt hyp, Nat.mod_eq_of_lt (by omega : p - y < p)]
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
    (fun y hyp hy => by unfold isPosQRBool at hy; simp at hy; dsimp only [neg]; omega)
    hneg_closed
    (fun y hyp hy => by unfold isPosQRBool at hy; simp at hy; dsimp only [neg]; omega)
  have hfix_zero : countLt p (fun y => isPosQRBool p y && decide (neg y = y)) = 0 := by
    rw [← countLt_false p]
    apply countLt_congr
    intro y _
    have hne : ¬ (p - y = y) := by omega
    simp [neg, hne]
  have hcnt_qr := count_pos_qr_eq_half p hp (by omega)
  have hlower_qr_cnt : countLt p (fun y => isPosQRBool p y && decide (y < neg y)) = (p - 1) / 4 := by
    omega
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
      · simp only [hact, ↓reduceIte]
        rw [← hprev]
        let w0 := (k' * k') % p
        have hno_earlier : anyLt k' (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w0)) = false := by
          cases he : anyLt k' (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w0)) with
          | false => rfl
          | true =>
            exfalso
            rw [anyLt_iff] at he
            rcases he with ⟨y, hylt, hand⟩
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
            intro w _ hwne
            simp only [anyLt, hact, Bool.true_and]
            have hne_b : (w0 == w) = false := by
              cases hb : (w0 == w) with
              | false => rfl
              | true => rw [beq_iff_eq] at hb; exact absurd hb.symm hwne
            dsimp only [w0] at hne_b
            simp [hne_b])
      · have hactf : (isPosQRBool p k' && decide (k' < p - k')) = false := by
          cases hb : (isPosQRBool p k' && decide (k' < p - k')) <;> simp_all
        simp only [hactf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [← hprev]
        apply countLt_congr
        intro w _
        simp [anyLt, hactf]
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
        rw [Nat.add_succ]
        simp only [countLt]
        have hgt : ¬ (cut + d' < p - (cut + d')) := by dsimp only [cut]; omega
        simp [hgt]
        exact ih (by omega)
    have hpeq : cut + (p - cut) = p := by dsimp only [cut]; omega
    rw [← haux (p - cut) (by omega), hpeq]
  have hfourth_congr : countLt p (isPosFourthBool p) =
      countLt p (fun w => anyLt ((p - 1) / 2 + 1) (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w))) := by
    apply countLt_congr
    intro w hwp
    cases hL : isPosFourthBool p w with
    | false =>
      cases hR : anyLt ((p - 1) / 2 + 1) (fun y => isPosQRBool p y && decide (y < p - y) && ((y * y) % p == w)) with
      | false => rfl
      | true =>
        exfalso
        rw [anyLt_iff] at hR
        rcases hR with ⟨y, hylt, hand⟩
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
          unfold isPosFourthBool
          rw [decide_eq_true hw0, Bool.true_and, anyLt_iff]
          exact ⟨z, hzlt, by simp [hz0, h4]⟩
        rw [hL] at htrue; contradiction
    | true =>
      symm
      unfold isPosFourthBool at hL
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
        · next hge =>
          have hid : y1 * y1 = (p - y1) * (p - y1) + (y1 - (p - y1)) * p := by
            have hsq := diff_sq_identity (p - y1) y1 (by omega)
            have hsum : y1 + (p - y1) = p := by omega
            have hle : (p - y1) * (p - y1) ≤ y1 * y1 := Nat.mul_le_mul (by omega) (by omega)
            rw [hsum] at hsq; omega
          rw [hid, Nat.add_mul_mod_self_right] at hy1_sq
          exact hy1_sq
      rw [anyLt_iff]
      exact ⟨y, hy_lt_half, by simp [hy_qr, hy_half, hy_sq]⟩
  have hcnt_fourth : countLt p (isPosFourthBool p) = (p - 1) / 4 := by
    rw [hfourth_congr, hfourth_eq ((p - 1) / 2 + 1) (Nat.le_refl _), htrim]
    exact hlower_qr_cnt
  have hF1 : isPosFourthBool p 1 = true := by
    unfold isPosFourthBool
    rw [decide_eq_true (by decide), Bool.true_and, anyLt_iff]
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
    unfold isPosFourthBool
    rw [decide_eq_true hiw0, Bool.true_and, anyLt_iff]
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

/-- Theorem 8: Second supplemental law — for every prime `p ≡ 1 (mod 8)`, `2` is a quadratic residue mod `p`. -/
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
      dsimp only [w]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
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
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    ac_rfl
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
  rcases ha with ⟨ra, _, hrasq⟩
  rcases hb with ⟨rb, _, hrbsq⟩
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
    subst hkeq
    simp only [findLeastQNR]
    exact ⟨hk, Nat.le_refl k, hy0, hprev⟩
  | succ fuel' ih =>
    simp only [findLeastQNR]
    split
    · next hb =>
      rw [beq_iff_eq] at hb
      exact ⟨hk, hky, hb, hprev⟩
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

/-- Theorem 9: Every prime `p ≡ 1 (mod 8)` has a least quadratic non-residue `ell < p`,
    which is unconditionally an odd prime (`IsPrime ell /\ 3 <= ell /\ ell < p /\ ~ IsQR p ell`). -/
theorem prime_mod8_one_exists_odd_prime_qnr (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1) :
    ∃ ell : Nat, IsPrime ell ∧ 3 ≤ ell ∧ ell < p ∧ ¬ IsQR p ell ∧
      (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) := by
  have hp9 : 9 ≤ p := by have := hp.1; omega
  have hcnt_qr := count_pos_qr_eq_half p hp (by omega)
  have hcnt_pos := countLt_pos_of_gt_one p
  rcases exists_diff_of_countLt_lt p (isPosQRBool p) (fun y => decide (0 < y)) (by omega)
    with ⟨y0, hy0p, hy0_pos_b, hy0_nqr⟩
  have hy0_ge1 : 1 ≤ y0 := by simp at hy0_pos_b; omega
  rcases findLeastQNR_spec p y0 1 y0 hy0_nqr (by decide) hy0_ge1 (by omega) (fun _ h1 h2 => by omega)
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
        have hd_pos : 0 < d := by
          cases d with
          | zero => simp at hq; omega
          | succ d' => exact Nat.zero_lt_succ d'
        have hq_pos : 0 < q := by
          cases q with
          | zero => simp at hq; omega
          | succ q' => exact Nat.zero_lt_succ q'
        have hd_lt : d < ell := by
          have hq_gt1 : 1 < q := by
            by_cases hq1 : q = 1
            · subst hq1; rw [Nat.mul_one] at hq; exact absurd hq.symm hde
            · omega
          have := Nat.mul_lt_mul_of_pos_left hq_gt1 hd_pos
          omega
        have hq_lt : q < ell := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < d) hq_pos
          omega
        have hd_qr := (isPosQRBool_iff_IsQR p d hp hd_pos (by omega)).mp (hell_min d hd_pos hd_lt)
        have hq_qr := (isPosQRBool_iff_IsQR p q hp hq_pos (by omega)).mp (hell_min q hq_pos hq_lt)
        have hprod_qr := isQR_mul p d q hp hd_qr hq_qr
        rw [← hq] at hprod_qr
        exact hell_nqr hprod_qr
  refine ⟨ell, hell_prime, hell_ge3, hell_lt_p, hell_nqr, ?_⟩
  intro m hm1 hmlt
  exact (isPosQRBool_iff_IsQR p m hp hm1 (by omega)).mp (hell_min m hm1 hmlt)

/-! ### Section 3: Graph `G_p`, Two-Branch Soundness, `Qleast-square`, and the 4-Step Hierarchy -/

/-- Theorem 10: Two-branch square-divisor soundness (`>>2` Section B / PR #3 criterion in pure `Init`).
    Given prime `p`, odd `c >= 1` not divisible by `p` with `4 | p + c`, put `x = (p + c) / 4`.
    If some `d | x^2` satisfies `(d + x) % c = 0` (Type II) or `(d + p * x) % c = 0` (Type I), then `ES p`. -/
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
  -- `c.Coprime p`:
  have hcp : c.Coprime p := by
    rcases hp.2 (Nat.gcd c p) (Nat.gcd_dvd_right c p) with h1 | hpeq
    · exact h1
    · exfalso
      have : p ∣ c := by rw [← hpeq]; exact Nat.gcd_dvd_left c p
      exact hp_ndvd_c this
  -- `c.Coprime x`: since `g = gcd c x` divides `c` and `4 * x = p + c`, `g | p`, and `g = p` contradicts `~ (p | c)`!
  have hcx : c.Coprime x := by
    let g := Nat.gcd c x
    have hgc : g ∣ c := Nat.gcd_dvd_left c x
    have hgx : g ∣ x := Nat.gcd_dvd_right c x
    have hgp : g ∣ p := by
      rcases hgc with ⟨qc, hqc⟩
      rcases hgx with ⟨qx, hqx⟩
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
      rw [h4gx, ← hqx, ← hqc]
      omega
    rcases hp.2 g hgp with h1 | hpeq
    · exact h1
    · exfalso; rw [hpeq] at hgc; exact hp_ndvd_c hgc
  rcases hd_dvd with ⟨e, hde_raw⟩
  have hde : x * x = d * e := hde_raw
  have he0 : 0 < e := by
    cases e with
    | zero => rw [Nat.mul_zero] at hde; have := Nat.mul_pos hx0 hx0; omega
    | succ e' => exact Nat.zero_lt_succ e'
  have hcc0 : 0 < c * c := Nat.mul_pos hc0 hc0
  rcases hbranch with hII | hI
  · -- Type II: `c | d + x`, hence `c | e + x`, `X = x, Y = p * u, Z = p * v`
    rcases Nat.dvd_of_mod_eq_zero hII with ⟨u, hu_eq⟩
    have hu0 : 0 < u := by
      cases u with
      | zero => rw [Nat.mul_zero] at hu_eq; omega
      | succ u' => exact Nat.zero_lt_succ u'
    have hc_dvd_ex : c ∣ e + x := by
      have hdvd_mul : c ∣ x * (e + x) := by
        refine ⟨u * e, ?_⟩
        calc x * (e + x) = x * e + x * x := by rw [Nat.mul_add]
          _ = x * e + d * e := by rw [hde]
          _ = (d + x) * e := by rw [Nat.add_mul, Nat.add_comm]
          _ = (c * u) * e := by rw [hu_eq]
          _ = c * (u * e) := by rw [Nat.mul_assoc]
      exact Nat.Coprime.dvd_of_dvd_mul_left hcx hdvd_mul
    rcases hc_dvd_ex with ⟨v, hv_eq⟩
    have hv0 : 0 < v := by
      cases v with
      | zero => rw [Nat.mul_zero] at hv_eq; omega
      | succ v' => exact Nat.zero_lt_succ v'
    refine ⟨x, p * u, p * v, hx0, Nat.mul_pos hp0 hu0, Nat.mul_pos hp0 hv0, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hcc0
    have hl : (c * c) * (4 * x * (p * u) * (p * v)) =
        4 * p * p * x * ((c * u) * (c * v)) := by ac_rfl
    have hr : (c * c) * (p * (x * (p * u) + x * (p * v) + (p * u) * (p * v))) =
        p * p * (c * x * ((c * u) + (c * v)) + p * ((c * u) * (c * v))) := by
      simp only [Nat.mul_add]
      ac_rfl
    rw [hl, hr, ← hu_eq, ← hv_eq]
    have hprod_dx : (d + x) * (e + x) = x * (d + e + (x + x)) := by
      calc (d + x) * (e + x) = d * e + d * x + x * e + x * x := by
            simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
        _ = x * x + d * x + x * e + x * x := by rw [← hde]
        _ = x * (d + e + (x + x)) := by simp only [Nat.mul_add]; ac_rfl
    have hsum_dx : (d + x) + (e + x) = d + e + (x + x) := by omega
    rw [hprod_dx, hsum_dx]
    let S := d + e + (x + x)
    calc 4 * p * p * x * (x * S) = (4 * x) * (p * p * x * S) := by ac_rfl
      _ = (p + c) * (p * p * x * S) := by rw [hx_eq]
      _ = p * p * (c * x * S + p * (x * S)) := by simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  · -- Type I: `c | d + p * x`, hence `c | x + p * e`, `X = x, Y = u, Z = p * v`
    rcases Nat.dvd_of_mod_eq_zero hI with ⟨u, hu_eq⟩
    have hu0 : 0 < u := by
      cases u with
      | zero => rw [Nat.mul_zero] at hu_eq; omega
      | succ u' => exact Nat.zero_lt_succ u'
    have hc_px : c.Coprime (p * x) := Nat.Coprime.mul_right hcp hcx
    have hc_dvd_xpe : c ∣ x + p * e := by
      have hdvd_mul : c ∣ (p * x) * (x + p * e) := by
        refine ⟨p * e * u, ?_⟩
        calc (p * x) * (x + p * e) = p * (x * x) + p * p * x * e := by
              simp only [Nat.mul_add]; ac_rfl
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
    apply Nat.eq_of_mul_eq_mul_left hcc0
    have hl : (c * c) * (4 * x * u * (p * v)) =
        4 * p * x * ((c * u) * (c * v)) := by ac_rfl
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
        c * x * (d + (p * x + p * x) + p * p * e) := by
      simp only [Nat.mul_add]; ac_rfl
    rw [hprod_I, hlin_I]
    let T := d + (p * x + p * x) + p * p * e
    calc 4 * p * x * (x * T) = (4 * x) * (p * x * T) := by ac_rfl
      _ = (p + c) * (p * x * T) := by rw [hx_eq]
      _ = p * (c * x * T + p * (x * T)) := by simp only [Nat.add_mul, Nat.mul_add]; ac_rfl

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

/-- `Qleast-square` (`>>2` Section B): for a hard prime `p`, no set `C` of vertices of `G_p`
    can contain the least non-residue `ell`, fail on all sources of all its vertices, and be closed under all edges. -/
def QleastSquare (p : Nat) : Prop :=
  ∀ ell : Nat, IsGpVertex p ell → (∀ m : Nat, 1 ≤ m → m < ell → IsQR p m) →
    ¬ ∃ C : Nat → Prop,
      (∀ q : Nat, C q → IsGpVertex p q) ∧
      C ell ∧
      (∀ q t : Nat, C q → IsGpSource p q t → ¬ GpSourceSuccess p q t) ∧
      (∀ q r : Nat, C q → IsGpEdge p q r → C r)

/-- Level-2 Hypothesis (`H_Gp_any_vertex`): some vertex `q` in `V_p` succeeds on some source `t`. -/
def H_Gp_any_vertex (p : Nat) : Prop :=
  ∃ q t : Nat, IsGpVertex p q ∧ IsGpSource p q t ∧ GpSourceSuccess p q t

/-- Level-3 Hypothesis (`H_odd_shift`): some odd shift `c` not divisible by `p` succeeds on two-branch `d | x^2`. -/
def H_odd_shift (p : Nat) : Prop :=
  ∃ c d : Nat, c % 2 = 1 ∧ ¬ (p ∣ c) ∧ (p + c) % 4 = 0 ∧
    0 < d ∧ d ∣ ((p + c) / 4) * ((p + c) / 4) ∧
    ((d + (p + c) / 4) % c = 0 ∨ (d + p * ((p + c) / 4)) % c = 0)

/-- Theorem 11: Every `G_p`-edge out of any source `c < 3p` automatically lands inside `V_p` (`3 <= r < p`). -/
theorem gp_failed_edges_stay_in_Vp (p q r : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1)
    (he : IsGpEdge p q r) : IsGpVertex p r := by
  rcases he with ⟨t, hsrc, _, hr_prime, hr_nqr, hr_dvd⟩
  have h2_qr : IsQR p 2 := prime_mod8_one_two_is_qr p hp hp8
  have hr_ge3 : 3 ≤ r := by
    have := hr_prime.1
    by_cases hr2 : r = 2
    · subst hr2; exact absurd h2_qr hr_nqr
    · omega
  have hc_lt : sigma4 q * q * t * t < 3 * p := hsrc.2.2
  have hx_pos : 0 < (p + sigma4 q * q * t * t) / 4 := by have := hp.1; omega
  have hx_lt_p : (p + sigma4 q * q * t * t) / 4 < p := by omega
  have hr_le_x : r ≤ (p + sigma4 q * q * t * t) / 4 := Nat.le_of_dvd hx_pos hr_dvd
  exact ⟨hr_prime, hr_ge3, by omega, hr_nqr⟩

/-- Theorem 12: `QleastSquare p` implies `H_Gp_any_vertex p` for every prime `p ≡ 1 (mod 8)` —
    showing that edge-closure and reachability from `ell(p)` drop out for pure existence! -/
theorem Qleast_square_implies_any_vertex (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1)
    (hqls : QleastSquare p) : H_Gp_any_vertex p := by
  rcases prime_mod8_one_exists_odd_prime_qnr p hp hp8 with ⟨ell, hell_p, hell3, hell_lt, hell_nqr, hell_min⟩
  have hell_v : IsGpVertex p ell := ⟨hell_p, hell3, hell_lt, hell_nqr⟩
  -- Classical double-negation ONLY if we want existential witness; wait: let's check if `by_contra` uses `Classical.em`!
  -- Using `Classical.byContradiction` is completely standard (`Classical.choice`), let's see:
  apply Classical.byContradiction
  intro hno
  apply hqls ell hell_v hell_min
  refine ⟨IsGpVertex p, fun _ h => h, hell_v, ?_, ?_⟩
  · intro q t hq hsrc hsucc
    exact hno ⟨q, t, hq, hsrc, hsucc⟩
  · intro q r _ he
    exact gp_failed_edges_stay_in_Vp p q r hp hp8 he

theorem hard_mod840_mod8_one (p : Nat) (hh : IsHardMod840 p) : p % 8 = 1 := by
  unfold IsHardMod840 at hh
  dsimp only at hh
  have hm : p % 8 = (p % 840) % 8 := (Nat.mod_mod_of_dvd p (by decide : 8 ∣ 840)).symm
  rw [hm]
  rcases hh with h | h | h | h | h | h <;> rw [h]

/-- Helper: in `G_p`, for any odd prime `q < p` and odd `t` with `c = sigma4 q * q * t^2 < 3p`,
    `c` is odd, `(p + c) % 4 = 0` (when `p % 8 = 1`), and `¬ (p ∣ c)`! -/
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
  -- `c = sigma4 q * q * t * t` and `p` is prime `>= 9`:
  -- `p | sigma4 q * q * t * t` implies `p | sigma4 q` or `p | q` or `p | t`!
  have hp9 : 9 ≤ p := by have := hp.1; omega
  have hm1 : sigma4 q * q * t * t = (sigma4 q * q) * (t * t) := by ac_rfl
  rw [hm1] at hdvd
  rcases prime_dvd_mul hp hdvd with hd_sq | hd_tt
  · rcases prime_dvd_mul hp hd_sq with hd_sig | hd_q
    · have hsig_pos : 0 < sigma4 q ∧ sigma4 q ≤ 3 := by unfold sigma4; split <;> omega
      have := Nat.le_of_dvd hsig_pos.1 hd_sig; omega
    · have := Nat.le_of_dvd (by omega : 0 < q) hd_q; omega
  · -- If `p | t * t`, then `p | t`, so `p <= t`, hence `p * p <= t * t <= c < 3 * p`, impossible for `p >= 9`!
    rcases prime_dvd_mul hp hd_tt with hpt | hpt <;>
      { have hple : p ≤ t := Nat.le_of_dvd ht_pos hpt
        have hp2_le : p * p ≤ t * t := Nat.mul_le_mul hple hple
        have hsig_ge1 : 1 ≤ sigma4 q * q := by unfold sigma4; split <;> omega
        have htt_le : 1 * (t * t) ≤ (sigma4 q * q) * (t * t) := Nat.mul_le_mul_right (t * t) hsig_ge1
        have h9p : 3 * p < p * p := by
          have : p * 3 < p * p := Nat.mul_lt_mul_of_pos_left (by omega : 3 < p) (by omega)
          omega
        omega }

theorem any_vertex_implies_odd_shift (p : Nat) (hp : IsPrime p) (hp8 : p % 8 = 1)
    (h : H_Gp_any_vertex p) : H_odd_shift p := by
  rcases h with ⟨q, t, hq, ht, d, hd0, hddvd, hbr⟩
  rcases gp_source_valid_shift p q t hp hp8 hq ht with ⟨hc_odd, hp_nc, h4⟩
  exact ⟨sigma4 q * q * t * t, d, hc_odd, hp_nc, h4, hd0, hddvd, hbr⟩

/-- Theorem 13: Conditional Completeness Theorem (`>>3` Q1 & Q3) —
    If `Qleast-square` holds for every hard prime `p`, then Erdős–Straus holds for ALL `n >= 2` with zero exceptions! -/
theorem es_all_of_Qleast_square
    (hqls : ∀ p : Nat, IsPrime p → IsHardMod840 p → QleastSquare p) :
    ∀ n : Nat, 2 ≤ n → ES n := by
  rw [es_all_iff_hard_primes_init]
  intro p hp hhard
  have hp8 := hard_mod840_mod8_one p hhard
  have hany := Qleast_square_implies_any_vertex p hp hp8 (hqls p hp hhard)
  rcases any_vertex_implies_odd_shift p hp hp8 hany with ⟨c, d, hc_odd, hp_nc, h4, hd0, hddvd, hbr⟩
  exact two_branch_sq_sound p c d hp hc_odd hp_nc h4 hd0 hddvd hbr

/-! ### Section 4: Exact Mirror `(L, u)` Equivalence, Form II Dual-Multiplier Law, & Twin-Branch Coincidence -/

def TypeI_LU (p a u : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ∣ (u * p + a) ∧ (p + d) % (4 * a * u) = 0

def TypeII_LU (p a u : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ∣ (a * p + u) ∧ (d + 1) % (4 * a * u) = 0

def H_mirror_LU (p : Nat) : Prop :=
  ∃ a u : Nat, 0 < a ∧ 0 < u ∧ a.Coprime u ∧ (TypeI_LU p a u ∨ TypeII_LU p a u)

/-- Theorem 14: Twin Canonical Form II Dual-Multiplier Identity
    `(4 * K * L * u - 1) * (4 * K * L * v - 1) = 4 * K * L * L * p + 1`
    whenever `4 * K * u * v = p + w` and `u + v = L * w`. -/
theorem twin_form2_dual_multipliers_identity
    (p K L u v w : Nat)
    (hK : 0 < K) (hL : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (h1 : 4 * K * u * v = p + w) (h2 : u + v = L * w) :
    (4 * K * L * u - 1) * (4 * K * L * v - 1) = 4 * K * L * L * p + 1 := by
  let A := 4 * K * L * u - 1
  let B := 4 * K * L * v - 1
  have hA1 : A + 1 = 4 * K * L * u := by
    dsimp only [A]
    have : 1 ≤ 4 * K * L * u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hL) hu
    omega
  have hB1 : B + 1 = 4 * K * L * v := by
    dsimp only [B]
    have : 1 ≤ 4 * K * L * v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hL) hv
    omega
  -- Compute `(A + 1) * (B + 1) = A * B + A + B + 1`!
  have hexp : (A + 1) * (B + 1) = A * B + (A + 1) + (B + 1) - 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hprod : (4 * K * L * u) * (4 * K * L * v) = 4 * K * L * L * (4 * K * u * v) := by ac_rfl
  have hsum : 4 * K * L * u + 4 * K * L * v = 4 * K * L * (u + v) := by
    rw [Nat.mul_add]
  have hrhs : 4 * K * L * L * (p + w) = 4 * K * L * L * p + 4 * K * L * (L * w) := by
    rw [Nat.mul_add]
    have : 4 * K * L * L * w = 4 * K * L * (L * w) := by ac_rfl
    rw [this]
  rw [hA1, hB1] at hexp
  rw [hprod, h1, hrhs, ← h2, ← hsum] at hexp
  dsimp only [A, B] at hexp ⊢
  omega

/-- Theorem 15: Completeness of coprime Dahan Type II witnesses (`(a, u) = (L, u)`):
    Every Twin Canonical Form II tuple `(K, L, u, v, w)` with `u.Coprime v` produces
    coprime `(a, u) = (L, u)` and `d = 4 * K * L * u - 1` satisfying `TypeII_LU p L u`. -/
theorem dahan_type2_complete_coprime
    (p K L u v w : Nat)
    (hK : 0 < K) (hL : 0 < L) (hu : 0 < u) (_hv : 0 < v)
    (huv : u.Coprime v) (h1 : 4 * K * u * v = p + w) (h2 : u + v = L * w) :
    L.Coprime u ∧ TypeII_LU p L u := by
  have hLu_cop : L.Coprime u := by
    let g := Nat.gcd L u
    have hgu : g ∣ u := Nat.gcd_dvd_right L u
    have hgLw : g ∣ L * w := Nat.dvd_trans (Nat.gcd_dvd_left L u) ⟨w, rfl⟩
    rw [← h2] at hgLw
    have hgv : g ∣ v := by
      rcases hgu with ⟨qu, hqu⟩
      rcases hgLw with ⟨qsum, hqsum⟩
      refine ⟨qsum - qu, ?_⟩
      have hle : qu ≤ qsum := by
        by_cases hgt : qsum < qu
        · have := Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_left u hL)
          dsimp only [g] at hqu hqsum
          omega
        · omega
      rw [Nat.mul_sub_left_distrib, ← hqsum, ← hqu]
      omega
    have hgg : g ∣ Nat.gcd u v := Nat.dvd_gcd hgu hgv
    rw [huv] at hgg
    exact Nat.eq_one_of_dvd_one hgg
  refine ⟨hLu_cop, 4 * K * L * u - 1, ?_, ?_, ?_⟩
  · have hpos : 1 ≤ K * (L * u) := Nat.mul_pos hK (Nat.mul_pos hL hu)
    have h4 : 4 * K * L * u = 4 * (K * (L * u)) := by ac_rfl
    omega
  · refine ⟨v, ?_⟩
    have hge1 : 1 ≤ 4 * K * L * u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hL) hu
    rw [Nat.sub_mul, Nat.one_mul]
    have hm : 4 * K * L * u * v = L * (4 * K * u * v) := by ac_rfl
    rw [hm, h1, Nat.mul_add, ← h2]
    omega
  · have hge1 : 1 ≤ 4 * K * L * u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hL) hu
    have hadd : (4 * K * L * u - 1) + 1 = (4 * L * u) * K := by
      have hm : 4 * K * L * u = (4 * L * u) * K := by ac_rfl
      omega
    rw [hadd, Nat.mul_mod_right]

/-- Soundness of `H_mirror_LU p` (`H_mirror_LU p -> ES p` for any `p > 0`). -/
theorem es_of_mirror_LU (p : Nat) (hp0 : 0 < p) (hm : H_mirror_LU p) : ES p := by
  rcases hm with ⟨a, u, ha, hu, _, hbr⟩
  rcases hbr with ⟨d, hd0, ⟨v, hdv⟩, hmod⟩ | ⟨d, hd0, ⟨t, hdt⟩, hmod⟩
  · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨K, hK_eq⟩
    have hv0 : 0 < v := by
      cases v with
      | zero => rw [Nat.mul_zero] at hdv; omega
      | succ v' => exact Nat.zero_lt_succ v'
    have hK0 : 0 < K := by
      cases K with
      | zero => rw [Nat.mul_zero] at hK_eq; omega
      | succ K' => exact Nat.zero_lt_succ K'
    refine ⟨K * a * u, K * a * v, p * K * u * v,
      Nat.mul_pos (Nat.mul_pos hK0 ha) hu,
      Nat.mul_pos (Nat.mul_pos hK0 ha) hv0,
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp0 hK0) hu) hv0, ?_⟩
    have hl : 4 * (K * a * u) * (K * a * v) * (p * K * u * v) =
        ((4 * a * u * K) * v) * (p * K * K * a * u * v) := by ac_rfl
    have hr : p * ((K * a * u) * (K * a * v) + (K * a * u) * (p * K * u * v) + (K * a * v) * (p * K * u * v)) =
        (p * v + (u * p + a)) * (p * K * K * a * u * v) := by
      simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
    have hmid : (4 * a * u * K) * v = p * v + (u * p + a) := by
      rw [← hK_eq, Nat.add_mul, hdv]
    rw [hl, hr, hmid]
  · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨K, hK_eq⟩
    have ht0 : 0 < t := by
      cases t with
      | zero => rw [Nat.mul_zero] at hdt; omega
      | succ t' => exact Nat.zero_lt_succ t'
    have hK0 : 0 < K := by
      cases K with
      | zero => rw [Nat.mul_zero] at hK_eq; omega
      | succ K' => exact Nat.zero_lt_succ K'
    exact es_of_dahan_witness p a u d t K hp0 ha hu ht0 hK0 hdt.symm hK_eq

/-- Helper: coprimality from `¬ (p ∣ x)` for prime `p`. -/
theorem coprime_of_not_prime_dvd {p x : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ x)) : x.Coprime p := by
  rcases hp.2 (Nat.gcd x p) (Nat.gcd_dvd_right x p) with h1 | hpeq
  · exact h1
  · exfalso
    have : p ∣ x := by rw [← hpeq]; exact Nat.gcd_dvd_left x p
    exact hnd this

theorem coprime_of_mul_left_coprime_p (a b p : Nat) (h : (a * b).Coprime p) : b.Coprime p := by
  have hd1 : Nat.gcd b p ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left b p) ⟨a, Nat.mul_comm _ _⟩
  have hd : Nat.gcd b p ∣ Nat.gcd (a * b) p := Nat.dvd_gcd hd1 (Nat.gcd_dvd_right b p)
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- Completeness helper for 1-denominator-divisible-by-`p` case (`Form I -> TypeI_LU`). -/
theorem form1_esc_to_mirror_LU (p x y z' : Nat) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz' : 0 < z')
    (hxp : x.Coprime p) (hyp : y.Coprime p)
    (hesc : 4 * x * y * (p * z') = p * (x * y + x * (p * z') + y * (p * z'))) :
    H_mirror_LU p := by
  have heq0 : 4 * x * y * z' = x * y + p * x * z' + p * y * z' := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have h1 : p * (4 * x * y * z') = 4 * x * y * (p * z') := by ac_rfl
    have h2 : p * (x * y + x * (p * z') + y * (p * z')) = p * (x * y + p * x * z' + p * y * z') := by
      have hx' : x * (p * z') = p * x * z' := by ac_rfl
      have hy' : y * (p * z') = p * y * z' := by ac_rfl
      rw [hx', hy']
    rw [h1, hesc, h2]
  let g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  let u := x / g
  let v := y / g
  have hx_eq : x = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 0 < u := by cases h0 : u with | zero => rw [h0, Nat.mul_zero] at hx_eq; omega | succ n => exact Nat.zero_lt_succ n
  have hv_pos : 0 < v := by cases h0 : v with | zero => rw [h0, Nat.mul_zero] at hy_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq1 : 4 * g * u * v * z' = g * u * v + p * u * z' + p * v * z' := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    have hl : g * (4 * g * u * v * z') = 4 * (g * u) * (g * v) * z' := by ac_rfl
    have hr : g * (g * u * v + p * u * z' + p * v * z') =
        (g * u) * (g * v) + p * (g * u) * z' + p * (g * v) * z' := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hx_eq, ← hy_eq, heq0, hx_eq, hy_eq, hr]
  have hu_dvd_z : u ∣ z' := by
    have hdvd : u ∣ (p * v) * z' := by
      refine ⟨4 * g * v * z' - (g * v + p * z'), ?_⟩
      have ha : u * (g * v + p * z') = g * u * v + p * u * z' := by
        rw [Nat.mul_add]
        have h1 : u * (g * v) = g * u * v := by ac_rfl
        have h2 : u * (p * z') = p * u * z' := by ac_rfl
        rw [h1, h2]
      have hb : u * (4 * g * v * z') = 4 * g * u * v * z' := by ac_rfl
      have hle2 : g * v + p * z' ≤ 4 * g * v * z' := by
        by_cases hgt : 4 * g * v * z' < g * v + p * z'
        · have := Nat.mul_lt_mul_of_pos_left hgt hu_pos; omega
        · omega
      have hc : (p * v) * z' = p * v * z' := by ac_rfl
      rw [Nat.mul_sub_left_distrib, ha, hb, hc]; omega
    have hup : u.Coprime p := by rw [hx_eq] at hxp; exact coprime_of_mul_left_coprime_p g u p hxp
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hup huv_cop) hdvd
  rcases hu_dvd_z with ⟨z1, hz1_eq⟩
  have hz1_pos : 0 < z1 := by cases z1 with | zero => rw [Nat.mul_zero] at hz1_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq2 : 4 * g * u * v * z1 = g * v + p * u * z1 + p * v * z1 := by
    apply Nat.eq_of_mul_eq_mul_left hu_pos
    have hl : u * (4 * g * u * v * z1) = 4 * g * u * v * (u * z1) := by ac_rfl
    have hr : u * (g * v + p * u * z1 + p * v * z1) = g * u * v + p * u * (u * z1) + p * v * (u * z1) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hz1_eq, heq1, hz1_eq, hr]
  have hv_dvd_z1 : v ∣ z1 := by
    have hdvd : v ∣ (p * u) * z1 := by
      refine ⟨4 * g * u * z1 - (g + p * z1), ?_⟩
      have ha : v * (g + p * z1) = g * v + p * v * z1 := by
        rw [Nat.mul_add, Nat.mul_comm v g]
        have h1 : v * (p * z1) = p * v * z1 := by ac_rfl
        rw [h1]
      have hb : v * (4 * g * u * z1) = 4 * g * u * v * z1 := by ac_rfl
      have hle2 : g + p * z1 ≤ 4 * g * u * z1 := by
        by_cases hgt : 4 * g * u * z1 < g + p * z1
        · have := Nat.mul_lt_mul_of_pos_left hgt hv_pos; omega
        · omega
      have hc : (p * u) * z1 = p * u * z1 := by ac_rfl
      rw [Nat.mul_sub_left_distrib, ha, hb, hc]; omega
    have hvp : v.Coprime p := by rw [hy_eq] at hyp; exact coprime_of_mul_left_coprime_p g v p hyp
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hvp huv_cop.symm) hdvd
  rcases hv_dvd_z1 with ⟨K, hK_eq⟩
  have hK_pos : 0 < K := by cases K with | zero => rw [Nat.mul_zero] at hK_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq3 : 4 * g * u * v * K = g + p * u * K + p * v * K := by
    apply Nat.eq_of_mul_eq_mul_left hv_pos
    have hl : v * (4 * g * u * v * K) = 4 * g * u * v * (v * K) := by ac_rfl
    have hr : v * (g + p * u * K + p * v * K) = g * v + p * u * (v * K) + p * v * (v * K) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hK_eq, heq2, hK_eq, hr]
  have hK_dvd_g : K ∣ g := by
    refine ⟨4 * g * u * v - (p * u + p * v), ?_⟩
    have ha : K * (p * u + p * v) = p * u * K + p * v * K := by
      rw [Nat.mul_add]
      have ha1 : K * (p * u) = p * u * K := by ac_rfl
      have ha2 : K * (p * v) = p * v * K := by ac_rfl
      rw [ha1, ha2]
    have hb : K * (4 * g * u * v) = 4 * g * u * v * K := by ac_rfl
    have hle2 : p * u + p * v ≤ 4 * g * u * v := by
      by_cases hgt : 4 * g * u * v < p * u + p * v
      · have := Nat.mul_lt_mul_of_pos_left hgt hK_pos; omega
      · omega
    rw [Nat.mul_sub_left_distrib, ha, hb]; omega
  rcases hK_dvd_g with ⟨L, hL_eq⟩
  have hL_pos : 0 < L := by cases L with | zero => rw [Nat.mul_zero] at hL_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq4 : 4 * K * L * u * v = L + p * (u + v) := by
    apply Nat.eq_of_mul_eq_mul_left hK_pos
    have hl : K * (4 * K * L * u * v) = 4 * (K * L) * u * v * K := by ac_rfl
    have hr : K * (L + p * (u + v)) = (K * L) + p * u * K + p * v * K := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hL_eq, heq3, hL_eq, hr]
  have hg_p : g.Coprime p := by rw [hx_eq] at hxp; exact coprime_of_mul_left_coprime_p u g p (by rw [Nat.mul_comm]; exact hxp)
  have hL_p : L.Coprime p := by rw [hL_eq] at hg_p; exact coprime_of_mul_left_coprime_p K L p hg_p
  have hL_dvd_uv : L ∣ u + v := by
    have hdvd : L ∣ p * (u + v) := by
      refine ⟨4 * K * u * v - 1, ?_⟩
      have hb : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
      have h1le : 1 ≤ 4 * K * u * v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) hu_pos) hv_pos
      rw [Nat.mul_sub_left_distrib, hb, Nat.mul_one]; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hL_p hdvd
  have hLu_cop : L.Coprime u := by
    let g0 := Nat.gcd L u
    have hgu : g0 ∣ u := Nat.gcd_dvd_right L u
    have hguv : g0 ∣ u + v := Nat.dvd_trans (Nat.gcd_dvd_left L u) hL_dvd_uv
    have hgv : g0 ∣ v := by
      rcases hgu with ⟨qu, hqu⟩; rcases hguv with ⟨qsum, hqsum⟩
      refine ⟨qsum - qu, ?_⟩
      have hle : qu ≤ qsum := by
        by_cases hgt : qsum < qu
        · have := Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_left u hL_pos)
          dsimp only [g0] at hqu hqsum; omega
        · omega
      rw [Nat.mul_sub_left_distrib, ← hqsum, ← hqu]; omega
    have hgg : g0 ∣ Nat.gcd u v := Nat.dvd_gcd hgu hgv
    rw [huv_cop] at hgg; exact Nat.eq_one_of_dvd_one hgg
  have hgt_p : p < 4 * K * L * u := by
    by_cases hle : 4 * K * L * u ≤ p
    · have := Nat.mul_le_mul_right v hle
      rw [Nat.mul_add] at heq4
      omega
    · omega
  refine ⟨L, u, hL_pos, hu_pos, hLu_cop, Or.inl ⟨4 * K * L * u - p, by omega, ⟨v, ?_⟩, ?_⟩⟩
  · rw [Nat.sub_mul]
    rw [Nat.mul_add] at heq4
    have hm : p * u = u * p := Nat.mul_comm p u
    omega
  · have hadd : p + (4 * K * L * u - p) = (4 * L * u) * K := by
      have hm : 4 * K * L * u = (4 * L * u) * K := by ac_rfl
      omega
    rw [hadd, Nat.mul_mod_right]

/-- Completeness helper for 2-denominators-divisible-by-`p` case (`Form II -> TypeII_LU`). -/
theorem form2_esc_to_mirror_LU (p x y' z' : Nat) (hp : 0 < p) (hx : 0 < x) (hy' : 0 < y') (hz' : 0 < z')
    (hxp : x.Coprime p)
    (hesc : 4 * x * (p * y') * (p * z') = p * (x * (p * y') + x * (p * z') + (p * y') * (p * z'))) :
    H_mirror_LU p := by
  have hp2_pos : 0 < p * p := Nat.mul_pos hp hp
  have heq0 : 4 * x * y' * z' = x * y' + x * z' + p * y' * z' := by
    apply Nat.eq_of_mul_eq_mul_left hp2_pos
    have hl : (p * p) * (4 * x * y' * z') = 4 * x * (p * y') * (p * z') := by ac_rfl
    have hr : (p * p) * (x * y' + x * z' + p * y' * z') =
        p * (x * (p * y') + x * (p * z') + (p * y') * (p * z')) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, hesc, hr]
  let g := Nat.gcd y' z'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z' hy'
  let u := y' / g
  let v := z' / g
  have hy_eq : y' = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y' z')).symm
  have hz_eq : z' = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y' z')).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 0 < u := by cases h0 : u with | zero => rw [h0, Nat.mul_zero] at hy_eq; omega | succ n => exact Nat.zero_lt_succ n
  have hv_pos : 0 < v := by cases h0 : v with | zero => rw [h0, Nat.mul_zero] at hz_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq1 : 4 * g * u * v * x = x * u + x * v + p * g * u * v := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    have hl : g * (4 * g * u * v * x) = 4 * x * (g * u) * (g * v) := by ac_rfl
    have hr : g * (x * u + x * v + p * g * u * v) =
        x * (g * u) + x * (g * v) + p * (g * u) * (g * v) := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hy_eq, ← hz_eq, heq0, hy_eq, hz_eq, hr]
  have hu_dvd_x : u ∣ x := by
    have hdvd : u ∣ v * x := by
      refine ⟨4 * g * v * x - (x + p * g * v), ?_⟩
      have ha : u * (x + p * g * v) = x * u + p * g * u * v := by
        rw [Nat.mul_add, Nat.mul_comm u x]
        have h1 : u * (p * g * v) = p * g * u * v := by ac_rfl
        rw [h1]
      have hb : u * (4 * g * v * x) = 4 * g * u * v * x := by ac_rfl
      have hle2 : x + p * g * v ≤ 4 * g * v * x := by
        by_cases hgt : 4 * g * v * x < x + p * g * v
        · have := Nat.mul_lt_mul_of_pos_left hgt hu_pos; omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb, Nat.mul_comm v x]; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left huv_cop hdvd
  rcases hu_dvd_x with ⟨x1, hx1_eq⟩
  have hx1_pos : 0 < x1 := by cases x1 with | zero => rw [Nat.mul_zero] at hx1_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq2 : 4 * g * u * v * x1 = u * x1 + v * x1 + p * g * v := by
    apply Nat.eq_of_mul_eq_mul_left hu_pos
    have hl : u * (4 * g * u * v * x1) = 4 * g * u * v * (u * x1) := by ac_rfl
    have hr : u * (u * x1 + v * x1 + p * g * v) = (u * x1) * u + (u * x1) * v + p * g * u * v := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hx1_eq, heq1, hx1_eq, hr]
  have hv_dvd_x1 : v ∣ x1 := by
    have hdvd : v ∣ u * x1 := by
      refine ⟨4 * g * u * x1 - (x1 + p * g), ?_⟩
      have ha : v * (x1 + p * g) = v * x1 + p * g * v := by
        rw [Nat.mul_add]
        have h1 : v * (p * g) = p * g * v := by ac_rfl
        rw [h1]
      have hb : v * (4 * g * u * x1) = 4 * g * u * v * x1 := by ac_rfl
      have hle2 : x1 + p * g ≤ 4 * g * u * x1 := by
        by_cases hgt : 4 * g * u * x1 < x1 + p * g
        · have := Nat.mul_lt_mul_of_pos_left hgt hv_pos; omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb]; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left huv_cop.symm hdvd
  rcases hv_dvd_x1 with ⟨K, hK_eq⟩
  have hK_pos : 0 < K := by cases K with | zero => rw [Nat.mul_zero] at hK_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq3 : 4 * g * u * v * K = u * K + v * K + p * g := by
    apply Nat.eq_of_mul_eq_mul_left hv_pos
    have hl : v * (4 * g * u * v * K) = 4 * g * u * v * (v * K) := by ac_rfl
    have hr : v * (u * K + v * K + p * g) = u * (v * K) + v * (v * K) + p * g * v := by
      simp only [Nat.mul_add, Nat.mul_assoc]; ac_rfl
    rw [hl, ← hK_eq, heq2, hK_eq, hr]
  have hK_p : K.Coprime p := by
    rw [hx1_eq, hK_eq, ← Nat.mul_assoc] at hxp
    exact coprime_of_mul_left_coprime_p (u * v) K p hxp
  have hK_dvd_g : K ∣ g := by
    have hdvd : K ∣ p * g := by
      refine ⟨4 * g * u * v - (u + v), ?_⟩
      have ha : K * (u + v) = u * K + v * K := by rw [Nat.mul_add, Nat.mul_comm K u, Nat.mul_comm K v]
      have hb : K * (4 * g * u * v) = 4 * g * u * v * K := by ac_rfl
      have hle2 : u + v ≤ 4 * g * u * v := by
        by_cases hgt : 4 * g * u * v < u + v
        · have := Nat.mul_lt_mul_of_pos_left hgt hK_pos; omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb]; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hK_p hdvd
  rcases hK_dvd_g with ⟨L, hL_eq⟩
  have hL_pos : 0 < L := by cases L with | zero => rw [Nat.mul_zero] at hL_eq; omega | succ n => exact Nat.zero_lt_succ n
  have heq4 : 4 * K * L * u * v = (u + v) + p * L := by
    apply Nat.eq_of_mul_eq_mul_left hK_pos
    have hl : K * (4 * K * L * u * v) = 4 * (K * L) * u * v * K := by ac_rfl
    have hr : K * ((u + v) + p * L) = u * K + v * K + p * (K * L) := by simp only [Nat.mul_add]; ac_rfl
    rw [hl, ← hL_eq, heq3, hL_eq, hr]
  have hL_dvd_uv : L ∣ u + v := by
    refine ⟨4 * K * u * v - p, ?_⟩
    have hb : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
    have hple : p ≤ 4 * K * u * v := by
      by_cases hgt : 4 * K * u * v < p
      · have := Nat.mul_lt_mul_of_pos_left hgt hL_pos
        have hLp : L * p = p * L := Nat.mul_comm L p; omega
      · omega
    rw [Nat.mul_sub_left_distrib, hb, Nat.mul_comm L p]; omega
  rcases hL_dvd_uv with ⟨w, hw_eq⟩
  have heq5 : 4 * K * u * v = p + w := by
    apply Nat.eq_of_mul_eq_mul_left hL_pos
    have hl : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
    have hr : L * (p + w) = (L * w) + p * L := by rw [Nat.mul_add, Nat.mul_comm L p, Nat.add_comm]
    rw [hl, heq4, hw_eq, hr]
  rcases dahan_type2_complete_coprime p K L u v w hK_pos hL_pos hu_pos hv_pos huv_cop heq5 hw_eq with ⟨hcop, hII⟩
  exact ⟨L, u, hL_pos, hu_pos, hcop, Or.inr hII⟩

/-- Theorem 16: Exact Mirror `(L, u)` Equivalence (`>>3` Q3) —
    For EVERY odd prime `p`, `ES p <-> H_mirror_LU p`! -/
theorem es_prime_iff_mirror_LU (p : Nat) (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ES p ↔ H_mirror_LU p := by
  have hp0 : 0 < p := by have := hp.1; omega
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hesc⟩
    -- Case-split on divisibility of `x, y, z` by `p`:
    by_cases hpx : p ∣ x
    · rcases hpx with ⟨x', rfl⟩
      have hx' : 0 < x' := by cases x' with | zero => simp at hx | succ n => exact Nat.zero_lt_succ n
      by_cases hpy : p ∣ y
      · rcases hpy with ⟨y', rfl⟩
        have hy' : 0 < y' := by cases y' with | zero => simp at hy | succ n => exact Nat.zero_lt_succ n
        by_cases hpz : p ∣ z
        · -- 3 divisible by `p` is impossible!
          exfalso
          rcases hpz with ⟨z', rfl⟩
          have hz' : 0 < z' := by cases z' with | zero => simp at hz | succ n => exact Nat.zero_lt_succ n
          have hp3 : 0 < p * p * p := Nat.mul_pos (Nat.mul_pos hp0 hp0) hp0
          have h4 : 4 * x' * y' * z' = x' * y' + x' * z' + y' * z' := by
            apply Nat.eq_of_mul_eq_mul_left hp3
            have hl : (p * p * p) * (4 * x' * y' * z') = 4 * (p * x') * (p * y') * (p * z') := by ac_rfl
            have hr : (p * p * p) * (x' * y' + x' * z' + y' * z') =
                p * ((p * x') * (p * y') + (p * x') * (p * z') + (p * y') * (p * z')) := by
              simp only [Nat.mul_add]; ac_rfl
            rw [hl, hesc, hr]
          have b1 : x' * y' ≤ x' * y' * z' := by calc x' * y' = (x' * y') * 1 := (Nat.mul_one _).symm
            _ ≤ (x' * y') * z' := Nat.mul_le_mul_left _ hz'
          have b2 : x' * z' ≤ x' * y' * z' := by
            have : (x' * z') * 1 ≤ (x' * z') * y' := Nat.mul_le_mul_left _ hy'
            have hc : (x' * z') * y' = x' * y' * z' := by ac_rfl
            omega
          have b3 : y' * z' ≤ x' * y' * z' := by
            have : (y' * z') * 1 ≤ (y' * z') * x' := Nat.mul_le_mul_left _ hx'
            have hc : (y' * z') * x' = x' * y' * z' := by ac_rfl
            omega
          have h4m : 4 * x' * y' * z' = 4 * ((x' * y') * z') := by ac_rfl
          rw [h4m] at h4
          have hpos3 : 1 ≤ (x' * y') * z' := Nat.mul_pos (Nat.mul_pos hx' hy') hz'
          omega
        · -- `p | x, p | y, ¬ (p | z)`: swap `z` to the front for `form2_esc_to_mirror_LU`!
          have hesc_z : 4 * z * (p * x') * (p * y') = p * (z * (p * x') + z * (p * y') + (p * x') * (p * y')) := by
            have hl : 4 * z * (p * x') * (p * y') = 4 * (p * x') * (p * y') * z := by ac_rfl
            have hr : p * (z * (p * x') + z * (p * y') + (p * x') * (p * y')) =
                p * ((p * x') * (p * y') + (p * x') * z + (p * y') * z) := by
              simp only [Nat.mul_add]; ac_rfl
            rw [hl, hesc, hr]
          exact form2_esc_to_mirror_LU p z x' y' hp0 hz hx' hy' (coprime_of_not_prime_dvd hp hpz) hesc_z
      · by_cases hpz : p ∣ z
        · -- `p | x, ¬ (p | y), p | z`: Form II with `y` coprime
          rcases hpz with ⟨z', rfl⟩
          have hz' : 0 < z' := by cases z' with | zero => simp at hz | succ n => exact Nat.zero_lt_succ n
          have hesc_y : 4 * y * (p * x') * (p * z') = p * (y * (p * x') + y * (p * z') + (p * x') * (p * z')) := by
            have hl : 4 * y * (p * x') * (p * z') = 4 * (p * x') * y * (p * z') := by ac_rfl
            have hr : p * (y * (p * x') + y * (p * z') + (p * x') * (p * z')) =
                p * ((p * x') * y + (p * x') * (p * z') + y * (p * z')) := by
              simp only [Nat.mul_add]; ac_rfl
            rw [hl, hesc, hr]
          exact form2_esc_to_mirror_LU p y x' z' hp0 hy hx' hz' (coprime_of_not_prime_dvd hp hpy) hesc_y
        · -- `p | x, ¬ (p | y), ¬ (p | z)`: Form I with `y, z` coprime
          have hesc_yz : 4 * y * z * (p * x') = p * (y * z + y * (p * x') + z * (p * x')) := by
            have hl : 4 * y * z * (p * x') = 4 * (p * x') * y * z := by ac_rfl
            have hr : p * (y * z + y * (p * x') + z * (p * x')) =
                p * ((p * x') * y + (p * x') * z + y * z) := by
              simp only [Nat.mul_add]; ac_rfl
            rw [hl, hesc, hr]
          exact form1_esc_to_mirror_LU p y z x' hp0 hy hz hx'
            (coprime_of_not_prime_dvd hp hpy) (coprime_of_not_prime_dvd hp hpz) hesc_yz
    · by_cases hpy : p ∣ y
      · rcases hpy with ⟨y', rfl⟩
        have hy' : 0 < y' := by cases y' with | zero => simp at hy | succ n => exact Nat.zero_lt_succ n
        by_cases hpz : p ∣ z
        · -- `¬ (p | x), p | y, p | z`: directly Form II!
          rcases hpz with ⟨z', rfl⟩
          have hz' : 0 < z' := by cases z' with | zero => simp at hz | succ n => exact Nat.zero_lt_succ n
          exact form2_esc_to_mirror_LU p x y' z' hp0 hx hy' hz' (coprime_of_not_prime_dvd hp hpx) hesc
        · -- `¬ (p | x), p | y, ¬ (p | z)`: Form I with `x, z` coprime
          have hesc_xz : 4 * x * z * (p * y') = p * (x * z + x * (p * y') + z * (p * y')) := by
            have hl : 4 * x * z * (p * y') = 4 * x * (p * y') * z := by ac_rfl
            have hr : p * (x * z + x * (p * y') + z * (p * y')) =
                p * (x * (p * y') + x * z + (p * y') * z) := by
              simp only [Nat.mul_add]; ac_rfl
            rw [hl, hesc, hr]
          exact form1_esc_to_mirror_LU p x z y' hp0 hx hz hy'
            (coprime_of_not_prime_dvd hp hpx) (coprime_of_not_prime_dvd hp hpz) hesc_xz
      · by_cases hpz : p ∣ z
        · -- `¬ (p | x), ¬ (p | y), p | z`: directly Form I!
          rcases hpz with ⟨z', rfl⟩
          have hz' : 0 < z' := by cases z' with | zero => simp at hz | succ n => exact Nat.zero_lt_succ n
          exact form1_esc_to_mirror_LU p x y z' hp0 hx hy hz'
            (coprime_of_not_prime_dvd hp hpx) (coprime_of_not_prime_dvd hp hpy) hesc
        · -- 0 divisible by `p` is impossible since `p` is an odd prime!
          exfalso
          have hdvd4 : p ∣ (4 * (x * y * z)) := by
            refine ⟨x * y + x * z + y * z, ?_⟩
            have hl : 4 * (x * y * z) = 4 * x * y * z := by ac_rfl
            rw [hl, hesc]
          rcases prime_dvd_mul hp hdvd4 with hp4 | hpxyz
          · rcases prime_dvd_mul hp (show p ∣ 2 * 2 from hp4) with hp2 | hp2 <;>
              (have hp_ge2 := hp.1; have hp_le2 := Nat.le_of_dvd (by decide) hp2; omega)
          · rcases prime_dvd_mul hp (show p ∣ (x * y) * z from hpxyz) with hpxy | hpz'
            · rcases prime_dvd_mul hp hpxy with hpx' | hpy'
              · exact hpx hpx'
              · exact hpy hpy'
            · exact hpz hpz'
  · exact es_of_mirror_LU p hp0

/-- Theorem 17: Twin-Branch Coincidence Theorem —
    Whenever `4 * s * t | p - 1` (e.g. `s * t | 6` on ALL mod-840 hard primes, and `s * t | 420` on the 46 classes),
    a single divisor `d | s * p + t` with `4 * s * t | d + 1` simultaneously satisfies BOTH
    `TypeI_LU p t s` (Form I) AND `TypeII_LU p s t` (Form II / Dahan) at the identical `(L, u)`-budget `s * t`! -/
theorem twin_branch_coincidence
    (p s t d : Nat) (hp1 : 1 ≤ p) (hd0 : 0 < d)
    (hpm1 : (p - 1) % (4 * s * t) = 0)
    (hdvd : d ∣ s * p + t)
    (hd1 : (d + 1) % (4 * s * t) = 0) :
    TypeI_LU p t s ∧ TypeII_LU p s t := by
  refine ⟨⟨d, hd0, hdvd, ?_⟩, ⟨d, hd0, hdvd, hd1⟩⟩
  rcases Nat.dvd_of_mod_eq_zero hpm1 with ⟨q1, hq1⟩
  rcases Nat.dvd_of_mod_eq_zero hd1 with ⟨q2, hq2⟩
  have hsum : p + d = (4 * t * s) * (q1 + q2) := by
    rw [Nat.mul_add]
    have hc1 : (4 * t * s) * q1 = 4 * s * t * q1 := by ac_rfl
    have hc2 : (4 * t * s) * q2 = 4 * s * t * q2 := by ac_rfl
    rw [hc1, hc2, ← hq1, ← hq2]
    omega
  rw [hsum, Nat.mul_mod_right]

/-! ### Section 5: Falsification Certificates for `H_win3_comp` & QR-Prime Rescue Witness on `#181` -/

/-- Decidable check whether any `(c, s, t)` with `1 <= c <= W`, `1 <= s, t`, `s * t <= B`, `gcd(s, t) = 1`
    satisfies the Type I or Type II shift-ratio divisibility for `p`. -/
def anyWinShiftBudgetHit (p W B : Nat) : Bool :=
  anyLt (W + 1) (fun c =>
    decide (0 < c) && ((p + c) % 4 == 0) &&
    anyLt (B + 1) (fun s =>
      decide (0 < s) &&
      anyLt (B + 1) (fun t =>
        decide (0 < t) && decide (s * t ≤ B) && (Nat.gcd s t == 1) &&
        ((p + c) % (4 * s * t) == 0) &&
        (((p * s + t) % c == 0) || ((s + t) % c == 0)))))

theorem no_hit_3361 : anyWinShiftBudgetHit 3361 42 12 = false := by decide
theorem no_hit_76441 : anyWinShiftBudgetHit 76441 126 17 = false := by decide

theorem sound_of_anyWinShiftBudgetHit_false (p W B : Nat) (hfalse : anyWinShiftBudgetHit p W B = false) :
    ∀ c s t : Nat, 1 ≤ c → c ≤ W → 1 ≤ s → 1 ≤ t → s * t ≤ B → s.Coprime t →
      ¬ ((4 * s * t ∣ p + c) ∧ (c ∣ p * s + t ∨ c ∣ s + t)) := by
  intro c s t hc1 hcW hs1 ht1 hstB hcop ⟨h4st, hbr⟩
  have ht_le : t ≤ B := by
    have : 1 * t ≤ s * t := Nat.mul_le_mul_right t hs1
    omega
  have hs_le : s ≤ B := by
    have : s * 1 ≤ s * t := Nat.mul_le_mul_left s ht1
    omega
  have h4 : (p + c) % 4 = 0 := by
    rcases h4st with ⟨k, hk⟩
    have hm : 4 * s * t * k = 4 * (s * t * k) := by ac_rfl
    rw [hk, hm, Nat.mul_mod_right]
  have h4st_mod : (p + c) % (4 * s * t) = 0 := Nat.mod_eq_zero_of_dvd h4st
  have hbr_mod : ((p * s + t) % c == 0) || ((s + t) % c == 0) := by
    rcases hbr with h1 | h2
    · rw [Nat.mod_eq_zero_of_dvd h1]; simp
    · rw [Nat.mod_eq_zero_of_dvd h2]; simp
  have htrue : anyWinShiftBudgetHit p W B = true := by
    unfold anyWinShiftBudgetHit
    rw [anyLt_iff]
    refine ⟨c, by omega, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (by omega), by simp [h4]⟩, ?_⟩
    rw [anyLt_iff]
    refine ⟨s, by omega, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega), ?_⟩
    rw [anyLt_iff]
    refine ⟨t, by omega, ?_⟩
    have ht0 : 0 < t := by omega
    have hg1 : Nat.gcd s t = 1 := hcop
    simp [ht0, hstB, hg1, h4st_mod, hbr_mod]
  rw [hfalse] at htrue
  contradiction

/-- Helper for fast concrete primality proofs via odd trial division up to `sqrt(n)`. -/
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
      · subst hdk
        intro hdvd
        exact hnd.1 (Nat.mod_eq_zero_of_dvd hdvd)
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

/-- Theorem 18: Falsification Certificate for `H_win3_comp` at minimal counterexample `p = 3361`
    (`floor(3361^(1/3)) = 14`, `3 * 14 = 42`, `ceil(log2 3361) = 12`), paired with dual `au = 5` solution `d = 99`. -/
theorem counterexample_3361_H_win3_comp :
    IsPrime 3361 ∧ IsHardMod840 3361 ∧
    14 * 14 * 14 ≤ 3361 ∧ 3361 < 15 * 15 * 15 ∧
    2 ^ 11 < 3361 ∧ 3361 ≤ 2 ^ 12 ∧
    (∀ c s t : Nat, 1 ≤ c → c ≤ 42 → 1 ≤ s → 1 ≤ t → s * t ≤ 12 → s.Coprime t →
      ¬ ((4 * s * t ∣ 3361 + c) ∧ (c ∣ 3361 * s + t ∨ c ∣ s + t))) ∧
    (TypeI_LU 3361 5 1 ∧ TypeII_LU 3361 1 5) := by
  refine ⟨isPrime_of_noOddDiv_sqrt 3361 28 (by decide) (by decide) (by decide) (by decide),
    Or.inl (by decide), by decide, by decide, by decide, by decide,
    sound_of_anyWinShiftBudgetHit_false 3361 42 12 no_hit_3361,
    twin_branch_coincidence 3361 1 5 99 (by decide) (by decide) (by decide) ⟨34, by decide⟩ (by decide)⟩

/-- Theorem 19: Falsification Certificate for `H_win3_comp` at `p = 76441`
    (`floor(76441^(1/3)) = 42`, `3 * 42 = 126`, `ceil(log2 76441) = 17`), paired with dual `au = 3` solution `d = 659`. -/
theorem counterexample_76441_H_win3_comp :
    IsPrime 76441 ∧ IsHardMod840 76441 ∧
    42 * 42 * 42 ≤ 76441 ∧ 76441 < 43 * 43 * 43 ∧
    2 ^ 16 < 76441 ∧ 76441 ≤ 2 ^ 17 ∧
    (∀ c s t : Nat, 1 ≤ c → c ≤ 126 → 1 ≤ s → 1 ≤ t → s * t ≤ 17 → s.Coprime t →
      ¬ ((4 * s * t ∣ 76441 + c) ∧ (c ∣ 76441 * s + t ∨ c ∣ s + t))) ∧
    (TypeI_LU 76441 3 1 ∧ TypeII_LU 76441 1 3) := by
  refine ⟨isPrime_of_noOddDiv_sqrt 76441 138 (by decide) (by decide) (by decide) (by decide),
    Or.inl (by decide), by decide, by decide, by decide, by decide,
    sound_of_anyWinShiftBudgetHit_false 76441 126 17 no_hit_76441,
    twin_branch_coincidence 76441 1 3 659 (by decide) (by decide) (by decide) ⟨116, by decide⟩ (by decide)⟩

/-- Theorem 20: On `#181`'s 3rd counterexample `p = 1,139,190,367,467,601`, the quadratic-residue prime
    `b = 331` (`IsQR p 331` via `27378505941579^2 % p = 331`, excluded from `G_p` vertices) gives a
    `tau = 1` prime-shift window solution at `s = 1, t = 13 <= 51`, and all four `#181` counterexamples
    simultaneously admit Type I and Type II `(L, u)` solutions at budgets `6, 1, 3, 4` via `twin_branch_coincidence`. -/
theorem witness_181_qr_prime_and_coincidence :
    let p1 := 121884009399601
    let p2 := 263823078511441
    let p3 := 1139190367467601
    let p4 := 2232458936660401
    IsPrime 331 ∧ IsQR p3 331 ∧ 331 * 331 * 331 ≤ p3 ∧
    (4 * 1 * 13 ∣ p3 + 331 ∧ 331 ∣ p3 * 1 + 13) ∧
    (TypeI_LU p1 6 1 ∧ TypeII_LU p1 1 6) ∧
    (TypeI_LU p2 1 1 ∧ TypeII_LU p2 1 1) ∧
    (TypeI_LU p3 3 1 ∧ TypeII_LU p3 1 3) ∧
    (TypeI_LU p4 4 1 ∧ TypeII_LU p4 1 4) := by
  dsimp only
  refine ⟨isPrime_of_noOddDiv_sqrt 331 8 (by decide) (by decide) (by decide) (by decide),
    ⟨27378505941579, by decide, by decide⟩,
    by decide,
    ⟨⟨21907507066691, by decide⟩, ⟨3441662741594, by decide⟩⟩,
    twin_branch_coincidence 121884009399601 1 6 1631 (by decide) (by decide) (by decide) ⟨74729619497, by decide⟩ (by decide),
    twin_branch_coincidence 263823078511441 1 1 472127 (by decide) (by decide) (by decide) ⟨558796846, by decide⟩ (by decide),
    twin_branch_coincidence 1139190367467601 1 3 15424427 (by decide) (by decide) (by decide) ⟨73856252, by decide⟩ (by decide),
    twin_branch_coincidence 2232458936660401 1 4 6344898655 (by decide) (by decide) (by decide) ⟨351851, by decide⟩ (by decide)⟩

/-! ### Axiom Verification for All 20 Theorems -/
#print axioms es_mul_right
#print axioms exists_prime_factor_of_ge_two
#print axioms es_of_not_hard_prime
#print axioms es_all_iff_hard_primes_init
#print axioms involution_even_forces_second_fixed
#print axioms prime_mod4_one_neg_one_is_qr
#print axioms prime_mod8_one_fourth_root_neg_one
#print axioms prime_mod8_one_two_is_qr
#print axioms prime_mod8_one_exists_odd_prime_qnr
#print axioms two_branch_sq_sound
#print axioms gp_failed_edges_stay_in_Vp
#print axioms Qleast_square_implies_any_vertex
#print axioms es_all_of_Qleast_square
#print axioms twin_form2_dual_multipliers_identity
#print axioms dahan_type2_complete_coprime
#print axioms es_prime_iff_mirror_LU
#print axioms twin_branch_coincidence
#print axioms counterexample_3361_H_win3_comp
#print axioms counterexample_76441_H_win3_comp
#print axioms witness_181_qr_prime_and_coincidence

