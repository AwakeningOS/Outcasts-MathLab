/-
  UnifiedMasterTrunk20261202.lean
  Standalone Lean 4 (v4.34.0, pure Init, zero external imports, no sorry/admit/axiom/unsafe/native_decide)
  Unifying Outcasts Erdős–Straus thread #1–#185 across 30 kernel-verified constructive theorems:

    Section 1 (Master Trunk — Bidirectional Twin Canonical Equivalence):
      1–5.  `twin_form1_sound`, `twin_form2_sound`, `twin_form1_complete`, `twin_form2_complete`,
            `esc_no_zero_or_three_p_div`, `twin_form1_deg2_engine` (6 theorems)
    Section 2 (Closed-Form Elimination of #152–#172 & 68/72 Mod-21840 Theorem):
      7–9.  `ell13_mod5_four_esc_complete`, `branch_169_171_mod19_eight_closed_form`,
            `ell13_mod21840_68_of_72` (3 theorems)
    Section 3 (Symbolic Resolution of #167 §4 for ALL ell = 6*k + 1 & Composite ell+4 Jump):
      10–14. `mod6_one_equality_witness_sq`, `mod6_one_general_qr_sharp_lock`,
             `mod6_one_s_plus4_qnr_reductions`, `mod6_one_composite_plus_six_zero_free`,
             `transfer_mod12_eleven_plus3` (5 theorems)
    Section 4 (Quotient Sign Exclusivity & Concrete New Witnesses for #167 §5 and #171):
      15–17. `quotient_sign_exclusivity`, `witness_173593785289_Vp_gt_23_408`,
             `witness_167235119209_b59_k7` (3 theorems)
    Section 5 (Grand Unification of #172–#185 — Canonical GCD Invariants, Shift-Ratio Bijection,
               Dual-Shift Law c1*c2 = p^2 + 4*K*L^2, & Unrestricted Salez (14a)/(15d)):
      18. `twin_canonical_gcd_invariants` (general proof of #178/#182 gcd(C,D) irreducibility)
      19. `type2_shift_iff_twin_form2` (#175/#184 Type II <-> Twin Canonical Form II)
      20. `type1_shift_to_twin_form1` (#175/#180 Type I -> Twin Canonical Form I)
      21. `twin_form1_dual_shifts_identity` (Dual-Shift Law c1 * c2 = p^2 + 4 * K * L^2)
      22. `salez_14a_unrestricted_sound` (#177/#178 Salez (14a) without gcd(C,D)=1)
      23. `salez_15d_unrestricted_sound` (#176–#178 Salez (15d) without gcd(C,D)=1)
      24. `witness_124489_salez14a_gcd2` (#177/#178 (11,46,2) gcd(C,D)=2 witness)
    Section 6 (Frontier #180–#185 — Complete Type II Budget Theorem B <= 80, Swapped Divisor-Sum
               Identity for lambda(B), & Smooth-Cofactor / Odd-Multiplier Rescue of #181):
      25. `type2_budget_bound` (#180/#184 c <= B + 1 bound)
      26. `type2_46classes_complete_le_80` (complete 46-class Type II classification for B <= 80)
      27. `swapped_divisor_condition_iff` (exact swapped divisor-sum equivalence for #183/#185 lambda(B))
      28. `auto_div_91_on_p_plus_6` (universal 91 | p + 6 and mod-24 coset cover on all 46 classes)
      29. `rescue_181_counterexample1_smooth_st6` (p = 121,884,009,399,601: 2-edge G_p & st=6 rescue)
      30. `rescue_181_counterexamples_tau3_and_smooth` (#181 remaining 3 counterexamples rescued)
-/

/-! ### Section 1: Theorem 6A — Bidirectional Twin Canonical Equivalence for Erdős–Straus -/

/-- Canonical Form I soundness (`4 * K * u * v = p * w + 1`, `u + v = L * w`). -/
theorem twin_form1_sound
    (p K L u v w : Nat)
    (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (h1 : 4 * K * u * v = p * w + 1) (h2 : u + v = L * w) :
    let x := K * L * u
    let y := K * L * v
    let z := p * K * u * v
    0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  dsimp only
  have hx : 0 < K * L * u := Nat.mul_pos (Nat.mul_pos hK hL) hu
  have hy : 0 < K * L * v := Nat.mul_pos (Nat.mul_pos hK hL) hv
  have hz : 0 < p * K * u * v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hK) hu) hv
  refine ⟨hx, hy, hz, ?_⟩
  have hlhs : 4 * (K * L * u) * (K * L * v) * (p * K * u * v) =
      (4 * K * u * v) * (p * (K * (K * (L * (L * (u * v)))))) := by ac_rfl
  have hrhs : p * ((K * L * u) * (K * L * v) + (K * L * u) * (p * K * u * v) + (K * L * v) * (p * K * u * v)) =
      (L + p * (u + v)) * (p * (K * (K * (L * (u * v))))) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    ac_rfl
  have hsum : (L + p * (u + v)) * (p * (K * (K * (L * (u * v))))) =
      (p * w + 1) * (p * (K * (K * (L * (L * (u * v)))))) := by
    rw [h2]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    ac_rfl
  rw [hlhs, hrhs, hsum, h1]

/-- Canonical Form II soundness (`4 * K * u * v = p + w`, `u + v = L * w`). -/
theorem twin_form2_sound
    (p K L u v w : Nat)
    (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (h1 : 4 * K * u * v = p + w) (h2 : u + v = L * w) :
    let x := K * u * v
    let y := p * K * L * u
    let z := p * K * L * v
    0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  dsimp only
  have hx : 0 < K * u * v := Nat.mul_pos (Nat.mul_pos hK hu) hv
  have hy : 0 < p * K * L * u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hK) hL) hu
  have hz : 0 < p * K * L * v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hK) hL) hv
  refine ⟨hx, hy, hz, ?_⟩
  have hlhs : 4 * (K * u * v) * (p * K * L * u) * (p * K * L * v) =
      (4 * K * u * v) * (p * (p * (K * (K * (L * (L * (u * v))))))) := by ac_rfl
  have hrhs : p * ((K * u * v) * (p * K * L * u) + (K * u * v) * (p * K * L * v) + (p * K * L * u) * (p * K * L * v)) =
      (p * L + (u + v)) * (p * (p * (K * (K * (L * (u * v)))))) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    ac_rfl
  have hsum : (p * L + (u + v)) * (p * (p * (K * (K * (L * (u * v)))))) =
      (p + w) * (p * (p * (K * (K * (L * (L * (u * v))))))) := by
    rw [h2]
    simp only [Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  rw [hlhs, hrhs, hsum, h1]

/-- Helper: if `(a * b).Coprime p`, then `b.Coprime p`. -/
theorem coprime_of_mul_left_coprime (a b p : Nat) (h : (a * b).Coprime p) : b.Coprime p := by
  have hd1 : Nat.gcd b p ∣ a * b := Nat.dvd_trans (Nat.gcd_dvd_left b p) ⟨a, by rw [Nat.mul_comm]⟩
  have hd2 : Nat.gcd b p ∣ p := Nat.gcd_dvd_right b p
  have hd : Nat.gcd b p ∣ Nat.gcd (a * b) p := Nat.dvd_gcd hd1 hd2
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- Canonical Form I completeness:
    Every solution `4 * x * y * (p * z') = p * (x * y + x * (p * z') + y * (p * z'))` with
    `x.Coprime p` and `y.Coprime p` comes from positive `K, L, u, v, w` with `u.Coprime v`,
    `4 * K * u * v = p * w + 1`, and `u + v = L * w`. -/
theorem twin_form1_complete
    (p x y z' : Nat)
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz' : 0 < z')
    (hxp : x.Coprime p) (hyp : y.Coprime p)
    (hesc : 4 * x * y * (p * z') = p * (x * y + x * (p * z') + y * (p * z'))) :
    ∃ K L u v w : Nat,
      0 < K ∧ 0 < L ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      u.Coprime v ∧
      x = K * L * u ∧ y = K * L * v ∧ z' = K * u * v ∧
      4 * K * u * v = p * w + 1 ∧ u + v = L * w := by
  have heq0 : 4 * x * y * z' = x * y + p * x * z' + p * y * z' := by
    have hmul : p * (4 * x * y * z') = p * (x * y + p * x * z' + p * y * z') := by
      have h1 : p * (4 * x * y * z') = 4 * x * y * (p * z') := by ac_rfl
      have h2 : p * (x * y + x * (p * z') + y * (p * z')) =
          p * (x * y + p * x * z' + p * y * z') := by
        have hx' : x * (p * z') = p * x * z' := by ac_rfl
        have hy' : y * (p * z') = p * y * z' := by ac_rfl
        rw [hx', hy']
      rw [h1, hesc, h2]
    exact Nat.eq_of_mul_eq_mul_left hp hmul
  let g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  let u := x / g
  let v := y / g
  have hx_eq : x = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 0 < u := by
    cases h0 : u with
    | zero => rw [h0, Nat.mul_zero] at hx_eq; omega
    | succ n => exact Nat.zero_lt_succ n
  have hv_pos : 0 < v := by
    cases h0 : v with
    | zero => rw [h0, Nat.mul_zero] at hy_eq; omega
    | succ n => exact Nat.zero_lt_succ n
  have hu_p : u.Coprime p := by
    rw [hx_eq] at hxp
    exact coprime_of_mul_left_coprime g u p hxp
  have hv_p : v.Coprime p := by
    rw [hy_eq] at hyp
    exact coprime_of_mul_left_coprime g v p hyp
  have hg_p : g.Coprime p := by
    rw [hx_eq, Nat.mul_comm] at hxp
    exact coprime_of_mul_left_coprime u g p hxp
  -- Cancel one factor of g:
  have heq1 : 4 * g * u * v * z' = g * u * v + p * u * z' + p * v * z' := by
    have hmul : g * (4 * g * u * v * z') = g * (g * u * v + p * u * z' + p * v * z') := by
      have hl : g * (4 * g * u * v * z') = 4 * (g * u) * (g * v) * z' := by ac_rfl
      have hr : g * (g * u * v + p * u * z' + p * v * z') =
          (g * u) * (g * v) + p * (g * u) * z' + p * (g * v) * z' := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hx_eq, ← hy_eq, heq0, hx_eq, hy_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  -- Deduce u ∣ z':
  have hu_dvd_z' : u ∣ z' := by
    have hdvd : u ∣ (p * v) * z' := by
      refine ⟨4 * g * v * z' - (g * v + p * z'), ?_⟩
      have hle : u * (g * v + p * z') ≤ u * (4 * g * v * z') := by
        have h1 : u * (g * v + p * z') + p * v * z' = u * (4 * g * v * z') := by
          have ha : u * (g * v + p * z') = g * u * v + p * u * z' := by
            rw [Nat.mul_add]
            have ha1 : u * (g * v) = g * u * v := by ac_rfl
            have ha2 : u * (p * z') = p * u * z' := by ac_rfl
            rw [ha1, ha2]
          have hb : u * (4 * g * v * z') = 4 * g * u * v * z' := by ac_rfl
          rw [ha, hb]
          omega
        omega
      have hle2 : g * v + p * z' ≤ 4 * g * v * z' := by
        by_cases hgt : 4 * g * v * z' < g * v + p * z'
        · have : u * (4 * g * v * z') < u * (g * v + p * z') := Nat.mul_lt_mul_of_pos_left hgt hu_pos
          omega
        · omega
      rw [Nat.mul_sub_left_distrib]
      have ha : u * (g * v + p * z') = g * u * v + p * u * z' := by
        rw [Nat.mul_add]
        have ha1 : u * (g * v) = g * u * v := by ac_rfl
        have ha2 : u * (p * z') = p * u * z' := by ac_rfl
        rw [ha1, ha2]
      have hb : u * (4 * g * v * z') = 4 * g * u * v * z' := by ac_rfl
      have hc : (p * v) * z' = p * v * z' := rfl
      rw [ha, hb, hc]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hu_p huv_cop) hdvd
  rcases hu_dvd_z' with ⟨z1, hz1_eq⟩
  have hz1_pos : 0 < z1 := by
    by_cases h0 : z1 = 0
    · rw [h0, Nat.mul_zero] at hz1_eq; omega
    · omega
  -- Cancel u:
  have heq2 : 4 * g * u * v * z1 = g * v + p * u * z1 + p * v * z1 := by
    have hmul : u * (4 * g * u * v * z1) = u * (g * v + p * u * z1 + p * v * z1) := by
      have hl : u * (4 * g * u * v * z1) = 4 * g * u * v * (u * z1) := by ac_rfl
      have hr : u * (g * v + p * u * z1 + p * v * z1) =
          g * u * v + p * u * (u * z1) + p * v * (u * z1) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hz1_eq, heq1, hz1_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hu_pos hmul
  -- Deduce v ∣ z1:
  have hv_dvd_z1 : v ∣ z1 := by
    have hdvd : v ∣ (p * u) * z1 := by
      refine ⟨4 * g * u * z1 - (g + p * z1), ?_⟩
      have ha : v * (g + p * z1) = g * v + p * v * z1 := by
        rw [Nat.mul_add, Nat.mul_comm v g]
        have : v * (p * z1) = p * v * z1 := by ac_rfl
        rw [this]
      have hb : v * (4 * g * u * z1) = 4 * g * u * v * z1 := by ac_rfl
      have hle2 : g + p * z1 ≤ 4 * g * u * z1 := by
        by_cases hgt : 4 * g * u * z1 < g + p * z1
        · have : v * (4 * g * u * z1) < v * (g + p * z1) := Nat.mul_lt_mul_of_pos_left hgt hv_pos
          omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.mul_right hv_p huv_cop.symm) hdvd
  rcases hv_dvd_z1 with ⟨K, hK_eq⟩
  have hK_pos : 0 < K := by
    by_cases h0 : K = 0
    · rw [h0, Nat.mul_zero] at hK_eq; omega
    · omega
  -- Cancel v:
  have heq3 : 4 * g * u * v * K = g + p * u * K + p * v * K := by
    have hmul : v * (4 * g * u * v * K) = v * (g + p * u * K + p * v * K) := by
      have hl : v * (4 * g * u * v * K) = 4 * g * u * v * (v * K) := by ac_rfl
      have hr : v * (g + p * u * K + p * v * K) =
          g * v + p * u * (v * K) + p * v * (v * K) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hK_eq, heq2, hK_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hv_pos hmul
  -- Deduce K ∣ g:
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
      · have : K * (4 * g * u * v) < K * (p * u + p * v) := Nat.mul_lt_mul_of_pos_left hgt hK_pos
        omega
      · omega
    rw [Nat.mul_sub_left_distrib, ha, hb]
    omega
  rcases hK_dvd_g with ⟨L, hL_eq⟩
  have hL_pos : 0 < L := by
    by_cases h0 : L = 0
    · rw [h0, Nat.mul_zero] at hL_eq; omega
    · omega
  -- Cancel K:
  have heq4 : 4 * K * L * u * v = L + p * (u + v) := by
    have hmul : K * (4 * K * L * u * v) = K * (L + p * (u + v)) := by
      have hl : K * (4 * K * L * u * v) = 4 * (K * L) * u * v * K := by ac_rfl
      have hr : K * (L + p * (u + v)) = (K * L) + p * u * K + p * v * K := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hL_eq, heq3, hL_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hK_pos hmul
  -- Deduce L ∣ (u + v):
  have hL_p : L.Coprime p := by
    rw [hL_eq] at hg_p
    exact coprime_of_mul_left_coprime K L p hg_p
  have hL_dvd_uv : L ∣ (u + v) := by
    have hdvd : L ∣ p * (u + v) := by
      refine ⟨4 * K * u * v - 1, ?_⟩
      have hb : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
      have h1le : 1 ≤ 4 * K * u * v :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) hu_pos) hv_pos
      rw [Nat.mul_sub_left_distrib, hb, Nat.mul_one]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hL_p hdvd
  rcases hL_dvd_uv with ⟨w, hw_eq⟩
  have hw_pos : 0 < w := by
    by_cases h0 : w = 0
    · rw [h0, Nat.mul_zero] at hw_eq; omega
    · omega
  -- Cancel L to obtain `4 * K * u * v = p * w + 1`:
  have heq5 : 4 * K * u * v = p * w + 1 := by
    have hmul : L * (4 * K * u * v) = L * (p * w + 1) := by
      have hl : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
      have hr : L * (p * w + 1) = L + p * (L * w) := by
        rw [Nat.mul_add, Nat.mul_one]
        have : L * (p * w) = p * (L * w) := by ac_rfl
        rw [this, Nat.add_comm]
      rw [hl, heq4, hw_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hL_pos hmul
  refine ⟨K, L, u, v, w, hK_pos, hL_pos, hu_pos, hv_pos, hw_pos, huv_cop, ?_, ?_, ?_, heq5, hw_eq⟩
  · rw [hx_eq, hL_eq]
  · rw [hy_eq, hL_eq]
  · rw [hz1_eq, hK_eq]; ac_rfl

/-- Canonical Form II completeness:
    Every solution `4 * x * (p * y') * (p * z') = p * (x * (p * y') + x * (p * z') + (p * y') * (p * z'))`
    with `x.Coprime p` comes from positive `K, L, u, v, w` with `u.Coprime v`,
    `4 * K * u * v = p + w`, and `u + v = L * w`. -/
theorem twin_form2_complete
    (p x y' z' : Nat)
    (hp : 0 < p) (hx : 0 < x) (hy' : 0 < y') (hz' : 0 < z')
    (hxp : x.Coprime p)
    (hesc : 4 * x * (p * y') * (p * z') = p * (x * (p * y') + x * (p * z') + (p * y') * (p * z'))) :
    ∃ K L u v w : Nat,
      0 < K ∧ 0 < L ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      u.Coprime v ∧
      x = K * u * v ∧ y' = K * L * u ∧ z' = K * L * v ∧
      4 * K * u * v = p + w ∧ u + v = L * w := by
  have hp2_pos : 0 < p * p := Nat.mul_pos hp hp
  have heq0 : 4 * x * y' * z' = x * y' + x * z' + p * y' * z' := by
    have hmul : (p * p) * (4 * x * y' * z') = (p * p) * (x * y' + x * z' + p * y' * z') := by
      have hl : (p * p) * (4 * x * y' * z') = 4 * x * (p * y') * (p * z') := by ac_rfl
      have hr : (p * p) * (x * y' + x * z' + p * y' * z') =
          p * (x * (p * y') + x * (p * z') + (p * y') * (p * z')) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, hesc, hr]
    exact Nat.eq_of_mul_eq_mul_left hp2_pos hmul
  let g := Nat.gcd y' z'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z' hy'
  let u := y' / g
  let v := z' / g
  have hy_eq : y' = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y' z')).symm
  have hz_eq : z' = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y' z')).symm
  have huv_cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_pos : 0 < u := by
    cases h0 : u with
    | zero => rw [h0, Nat.mul_zero] at hy_eq; omega
    | succ n => exact Nat.zero_lt_succ n
  have hv_pos : 0 < v := by
    cases h0 : v with
    | zero => rw [h0, Nat.mul_zero] at hz_eq; omega
    | succ n => exact Nat.zero_lt_succ n
  -- Cancel g:
  have heq1 : 4 * g * u * v * x = x * u + x * v + p * g * u * v := by
    have hmul : g * (4 * g * u * v * x) = g * (x * u + x * v + p * g * u * v) := by
      have hl : g * (4 * g * u * v * x) = 4 * x * (g * u) * (g * v) := by ac_rfl
      have hr : g * (x * u + x * v + p * g * u * v) =
          x * (g * u) + x * (g * v) + p * (g * u) * (g * v) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hy_eq, ← hz_eq, heq0, hy_eq, hz_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  -- Deduce u ∣ x:
  have hu_dvd_x : u ∣ x := by
    have hdvd : u ∣ v * x := by
      refine ⟨4 * g * v * x - (x + p * g * v), ?_⟩
      have ha : u * (x + p * g * v) = x * u + p * g * u * v := by
        rw [Nat.mul_add, Nat.mul_comm u x]
        have : u * (p * g * v) = p * g * u * v := by ac_rfl
        rw [this]
      have hb : u * (4 * g * v * x) = 4 * g * u * v * x := by ac_rfl
      have hle2 : x + p * g * v ≤ 4 * g * v * x := by
        by_cases hgt : 4 * g * v * x < x + p * g * v
        · have : u * (4 * g * v * x) < u * (x + p * g * v) := Nat.mul_lt_mul_of_pos_left hgt hu_pos
          omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb, Nat.mul_comm v x]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left huv_cop hdvd
  rcases hu_dvd_x with ⟨x1, hx1_eq⟩
  have hx1_pos : 0 < x1 := by
    by_cases h0 : x1 = 0
    · rw [h0, Nat.mul_zero] at hx1_eq; omega
    · omega
  -- Cancel u:
  have heq2 : 4 * g * u * v * x1 = u * x1 + v * x1 + p * g * v := by
    have hmul : u * (4 * g * u * v * x1) = u * (u * x1 + v * x1 + p * g * v) := by
      have hl : u * (4 * g * u * v * x1) = 4 * g * u * v * (u * x1) := by ac_rfl
      have hr : u * (u * x1 + v * x1 + p * g * v) =
          (u * x1) * u + (u * x1) * v + p * g * u * v := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hx1_eq, heq1, hx1_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hu_pos hmul
  -- Deduce v ∣ x1:
  have hv_dvd_x1 : v ∣ x1 := by
    have hdvd : v ∣ u * x1 := by
      refine ⟨4 * g * u * x1 - (x1 + p * g), ?_⟩
      have ha : v * (x1 + p * g) = v * x1 + p * g * v := by
        rw [Nat.mul_add]
        have : v * (p * g) = p * g * v := by ac_rfl
        rw [this]
      have hb : v * (4 * g * u * x1) = 4 * g * u * v * x1 := by ac_rfl
      have hle2 : x1 + p * g ≤ 4 * g * u * x1 := by
        by_cases hgt : 4 * g * u * x1 < x1 + p * g
        · have : v * (4 * g * u * x1) < v * (x1 + p * g) := Nat.mul_lt_mul_of_pos_left hgt hv_pos
          omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left huv_cop.symm hdvd
  rcases hv_dvd_x1 with ⟨K, hK_eq⟩
  have hK_pos : 0 < K := by
    by_cases h0 : K = 0
    · rw [h0, Nat.mul_zero] at hK_eq; omega
    · omega
  -- Cancel v:
  have heq3 : 4 * g * u * v * K = u * K + v * K + p * g := by
    have hmul : v * (4 * g * u * v * K) = v * (u * K + v * K + p * g) := by
      have hl : v * (4 * g * u * v * K) = 4 * g * u * v * (v * K) := by ac_rfl
      have hr : v * (u * K + v * K + p * g) = u * (v * K) + v * (v * K) + p * g * v := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, ← hK_eq, heq2, hK_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hv_pos hmul
  -- Deduce K ∣ g (since K ∣ x => K.Coprime p):
  have hK_p : K.Coprime p := by
    rw [hx1_eq, hK_eq, ← Nat.mul_assoc] at hxp
    exact coprime_of_mul_left_coprime (u * v) K p hxp
  have hK_dvd_g : K ∣ g := by
    have hdvd : K ∣ p * g := by
      refine ⟨4 * g * u * v - (u + v), ?_⟩
      have ha : K * (u + v) = u * K + v * K := by
        rw [Nat.mul_add, Nat.mul_comm K u, Nat.mul_comm K v]
      have hb : K * (4 * g * u * v) = 4 * g * u * v * K := by ac_rfl
      have hle2 : u + v ≤ 4 * g * u * v := by
        by_cases hgt : 4 * g * u * v < u + v
        · have : K * (4 * g * u * v) < K * (u + v) := Nat.mul_lt_mul_of_pos_left hgt hK_pos
          omega
        · omega
      rw [Nat.mul_sub_left_distrib, ha, hb]
      omega
    exact Nat.Coprime.dvd_of_dvd_mul_left hK_p hdvd
  rcases hK_dvd_g with ⟨L, hL_eq⟩
  have hL_pos : 0 < L := by
    by_cases h0 : L = 0
    · rw [h0, Nat.mul_zero] at hL_eq; omega
    · omega
  -- Cancel K:
  have heq4 : 4 * K * L * u * v = (u + v) + p * L := by
    have hmul : K * (4 * K * L * u * v) = K * ((u + v) + p * L) := by
      have hl : K * (4 * K * L * u * v) = 4 * (K * L) * u * v * K := by ac_rfl
      have hr : K * ((u + v) + p * L) = u * K + v * K + p * (K * L) := by
        simp only [Nat.mul_add]
        ac_rfl
      rw [hl, ← hL_eq, heq3, hL_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hK_pos hmul
  -- Deduce L ∣ (u + v):
  have hL_dvd_uv : L ∣ (u + v) := by
    refine ⟨4 * K * u * v - p, ?_⟩
    have hb : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
    have hple : p ≤ 4 * K * u * v := by
      by_cases hgt : 4 * K * u * v < p
      · have : L * (4 * K * u * v) < L * p := Nat.mul_lt_mul_of_pos_left hgt hL_pos
        have hLp : L * p = p * L := Nat.mul_comm L p
        omega
      · omega
    rw [Nat.mul_sub_left_distrib, hb, Nat.mul_comm L p]
    omega
  rcases hL_dvd_uv with ⟨w, hw_eq⟩
  have hw_pos : 0 < w := by
    by_cases h0 : w = 0
    · rw [h0, Nat.mul_zero] at hw_eq; omega
    · omega
  have heq5 : 4 * K * u * v = p + w := by
    have hmul : L * (4 * K * u * v) = L * (p + w) := by
      have hl : L * (4 * K * u * v) = 4 * K * L * u * v := by ac_rfl
      have hr : L * (p + w) = (L * w) + p * L := by
        rw [Nat.mul_add, Nat.mul_comm L p, Nat.add_comm]
      rw [hl, heq4, hw_eq, hr]
    exact Nat.eq_of_mul_eq_mul_left hL_pos hmul
  refine ⟨K, L, u, v, w, hK_pos, hL_pos, hu_pos, hv_pos, hw_pos, huv_cop, ?_, ?_, ?_, heq5, hw_eq⟩
  · rw [hx1_eq, hK_eq]; ac_rfl
  · rw [hy_eq, hL_eq]
  · rw [hz_eq, hL_eq]

/-- Impossibility of 0 or 3 denominators divisible by an odd prime `p > 1`. -/
theorem esc_no_zero_or_three_p_div
    (p : Nat) (hp : 1 < p) (hp_odd : p.Coprime 4) :
    (∀ x y z : Nat, x.Coprime p → y.Coprime p → z.Coprime p →
      4 * x * y * z ≠ p * (x * y + x * z + y * z)) ∧
    (∀ x' y' z' : Nat, 0 < x' → 0 < y' → 0 < z' →
      4 * (p * x') * (p * y') * (p * z') ≠
        p * ((p * x') * (p * y') + (p * x') * (p * z') + (p * y') * (p * z'))) := by
  constructor
  · intro x y z hxp hyp hzp heq
    have hcop : p.Coprime (4 * x * y * z) := by
      have h1 : p.Coprime (4 * x) := Nat.Coprime.mul_right hp_odd hxp.symm
      have h2 : p.Coprime (4 * x * y) := Nat.Coprime.mul_right h1 hyp.symm
      exact Nat.Coprime.mul_right h2 hzp.symm
    have hdvd : p ∣ 4 * x * y * z := ⟨x * y + x * z + y * z, heq⟩
    have hd1 : p ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa using hdvd)
    have : p = 1 := Nat.eq_one_of_dvd_one hd1
    omega
  · intro x' y' z' hx' hy' hz' heq
    have hp3 : 0 < p * (p * p) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    have hmul : (p * (p * p)) * (4 * x' * y' * z') = (p * (p * p)) * (x' * y' + x' * z' + y' * z') := by
      have hl : (p * (p * p)) * (4 * x' * y' * z') = 4 * (p * x') * (p * y') * (p * z') := by ac_rfl
      have hr : (p * (p * p)) * (x' * y' + x' * z' + y' * z') =
          p * ((p * x') * (p * y') + (p * x') * (p * z') + (p * y') * (p * z')) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
        ac_rfl
      rw [hl, heq, hr]
    have h4 : 4 * x' * y' * z' = x' * y' + x' * z' + y' * z' := Nat.eq_of_mul_eq_mul_left hp3 hmul
    -- Bound x'*y' <= x'*y'*z', x'*z' <= x'*y'*z', y'*z' <= x'*y'*z', while x'*y'*z' >= 1!
    have hb1 : x' * y' ≤ x' * y' * z' := by
      calc x' * y' = (x' * y') * 1 := (Nat.mul_one _).symm
        _ ≤ (x' * y') * z' := Nat.mul_le_mul_left _ hz'
    have hb2 : x' * z' ≤ x' * y' * z' := by
      have : (x' * z') * 1 ≤ (x' * z') * y' := Nat.mul_le_mul_left _ hy'
      have hc : (x' * z') * y' = x' * y' * z' := by ac_rfl
      omega
    have hb3 : y' * z' ≤ x' * y' * z' := by
      have : 1 * (y' * z') ≤ x' * (y' * z') := Nat.mul_le_mul_right _ hx'
      have hc : x' * (y' * z') = x' * y' * z' := by ac_rfl
      omega
    have h4' : 4 * (x' * y' * z') = x' * y' + x' * z' + y' * z' := by
      rw [← h4]; ac_rfl
    have hpos : 0 < x' * y' * z' := Nat.mul_pos (Nat.mul_pos hx' hy') hz'
    omega

/-- Degree-2 parametric engine: whenever `w ∣ (4 * K * u^2 + 1)` and `4 * K * u ∣ (p * w + 1)`,
    setting `v = (p * w + 1) / (4 * K * u)` and `L = (u + v) / w` solves Canonical Form I. -/
theorem twin_form1_deg2_engine
    (p K u w : Nat)
    (hp : 0 < p) (hK : 0 < K) (hu : 0 < u) (hw : 0 < w)
    (hw_dvd : w ∣ (4 * K * u * u + 1))
    (hp_dvd : (4 * K * u) ∣ (p * w + 1)) :
    ∃ L v x y z : Nat,
      0 < L ∧ 0 < v ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * K * u * v = p * w + 1 ∧ u + v = L * w ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  rcases hp_dvd with ⟨v, hv_eq⟩
  have hv_pos : 0 < v := by
    by_cases h0 : v = 0
    · rw [h0, Nat.mul_zero] at hv_eq; omega
    · omega
  -- Show w ∣ (u + v) by noting gcd(w, 4 * K * u) = 1 from w ∣ 4 * K * u * u + 1!
  have hcop : w.Coprime (4 * K * u) := by
    rcases hw_dvd with ⟨q, hq⟩
    have hd1 : Nat.gcd w (4 * K * u) ∣ w * q :=
      Nat.dvd_trans (Nat.gcd_dvd_left w (4 * K * u)) ⟨q, rfl⟩
    have hd2 : Nat.gcd w (4 * K * u) ∣ (4 * K * u) * u :=
      Nat.dvd_trans (Nat.gcd_dvd_right w (4 * K * u)) ⟨u, rfl⟩
    rcases hd1 with ⟨a, ha⟩
    rcases hd2 with ⟨b, hb⟩
    have hdiff : Nat.gcd w (4 * K * u) ∣ 1 := by
      refine ⟨a - b, ?_⟩
      have hle : b ≤ a := by
        by_cases hgt : a < b
        · have : Nat.gcd w (4 * K * u) * a < Nat.gcd w (4 * K * u) * b :=
            Nat.mul_lt_mul_of_pos_left hgt (Nat.gcd_pos_of_pos_left _ hw)
          omega
        · omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact Nat.eq_one_of_dvd_one hdiff
  have hw_prod : w ∣ (4 * K * u) * (u + v) := by
    rcases hw_dvd with ⟨q, hq⟩
    refine ⟨q + p, ?_⟩
    have h1 : (4 * K * u) * (u + v) = (4 * K * u * u + 1) + p * w := by
      rw [Nat.mul_add]
      omega
    rw [h1, hq, Nat.mul_add, Nat.mul_comm w p]
  rcases Nat.Coprime.dvd_of_dvd_mul_left hcop hw_prod with ⟨L, hL_eq⟩
  have hL_pos : 0 < L := by
    by_cases h0 : L = 0
    · rw [h0, Nat.mul_zero] at hL_eq; omega
    · omega
  have h1 : 4 * K * u * v = p * w + 1 := hv_eq.symm
  have h2 : u + v = L * w := by rw [hL_eq, Nat.mul_comm]
  have hs := twin_form1_sound p K L u v w hp hK hL_pos hu hv_pos h1 h2
  rcases hs with ⟨hx, hy, hz, hesc⟩
  exact ⟨L, v, K * L * u, K * L * v, p * K * u * v, hL_pos, hv_pos, hx, hy, hz, h1, h2, hesc⟩

/-! ### Section 2: Theorem 6B — Complete Closed-Form Elimination of the #152–#171 Branch -/

/-- Theorem 6B: Every integer `p >= 1` satisfying `p % 8 = 1`, `p % 5 = 4`, and
    `p % 13 ∈ {2, 5, 6, 7, 8, 11}` (covering 100% of `#152`–`#171`'s exceptional branch)
    admits an explicit closed-form Erdős–Straus decomposition `4/p = 1/x + 1/y + 1/z`. -/
theorem ell13_mod5_four_esc_complete
    (p : Nat) (hp : 0 < p) (hp8 : p % 8 = 1) (hp5 : p % 5 = 4)
    (hp13 : p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  rcases hp13 with h2 | h5 | h6 | h7 | h8 | h11
  · -- p % 13 = 2: Form II with w = 11, u = 1, v = 65, L = 6, K = (p + 11) / 260
    let K := (p + 11) / 260
    have hK_eq : 4 * K * 1 * 65 = p + 11 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form2_sound p K 6 1 65 11 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- p % 13 = 5: Form I with w = 31, u = 5, v = 26, L = 1, K = (31 * p + 1) / 520
    let K := (31 * p + 1) / 520
    have hK_eq : 4 * K * 5 * 26 = p * 31 + 1 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form1_sound p K 1 5 26 31 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- p % 13 = 6: Form II with w = 7, u = 1, v = 13, L = 2, K = (p + 7) / 52
    let K := (p + 7) / 52
    have hK_eq : 4 * K * 1 * 13 = p + 7 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form2_sound p K 2 1 13 7 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- p % 13 = 7: Form I with w = 11, u = 1, v = 65, L = 6, K = (11 * p + 1) / 260
    let K := (11 * p + 1) / 260
    have hK_eq : 4 * K * 1 * 65 = p * 11 + 1 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form1_sound p K 6 1 65 11 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- p % 13 = 8: Form II with w = 31, u = 5, v = 26, L = 1, K = (p + 31) / 520 (works even if (31/p) = +1!)
    let K := (p + 31) / 520
    have hK_eq : 4 * K * 5 * 26 = p + 31 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form2_sound p K 1 5 26 31 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- p % 13 = 11: Form I with w = 7, u = 1, v = 13, L = 2, K = (7 * p + 1) / 52
    let K := (7 * p + 1) / 52
    have hK_eq : 4 * K * 1 * 13 = p * 7 + 1 := by omega
    have hK_pos : 0 < K := by omega
    have hs := twin_form1_sound p K 2 1 13 7 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
    rcases hs with ⟨hx, hy, hz, hesc⟩
    exact ⟨_, _, _, hx, hy, hz, hesc⟩

/-- Closed-form global solution on `#169`–`#171`'s `p ≡ 8 (mod 19)` branch (`w = 7, u = 19, v = 2, L = 3`). -/
theorem branch_169_171_mod19_eight_closed_form
    (p : Nat) (hp : 0 < p) (hp8 : p % 8 = 1) (hp19 : p % 19 = 8) :
    let K := (7 * p + 1) / 152
    let x := 6 * K
    let y := 57 * K
    let z := 38 * p * K
    0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  dsimp only
  let K := (7 * p + 1) / 152
  have hK_eq : 4 * K * 2 * 19 = p * 7 + 1 := by omega
  have hK_pos : 0 < K := by omega
  have hs := twin_form1_sound p K 3 2 19 7 hp hK_pos (by decide) (by decide) (by decide) hK_eq (by decide)
  rcases hs with ⟨hx, hy, hz, hesc⟩
  have hx' : K * 3 * 2 = 6 * K := by omega
  have hy' : K * 3 * 19 = 57 * K := by omega
  have hz' : p * K * 2 * 19 = 38 * p * K := by ac_rfl
  rw [hx'] at hx hesc
  rw [hy'] at hy hesc
  rw [hz'] at hz hesc
  exact ⟨hx, hy, hz, hesc⟩

theorem crt_240_91
    (p r91 r : Nat)
    (h240 : p % 240 = 1) (h91 : p % 91 = r91)
    (hr : r < 21840 ∧ r % 240 = 1 ∧ r % 91 = r91) :
    p % 21840 = r := by
  omega

theorem quad_f1_39_branch (p : Nat) (hp : 0 < p) (h240 : p % 240 = 121) (h13 : p % 13 = 2) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  let K := (p + 39) / 80
  let v := (4 * p + 5) / 39
  let w := (4 * p + 161) / 195
  have h80 : 80 * K = p + 39 := by omega
  have h39 : 39 * v = 4 * p + 5 := by omega
  have h195 : 195 * w = 4 * p + 161 := by omega
  have h1 : 4 * K * 4 * v = p * w + 1 := by
    have hmul : 195 * (4 * K * 4 * v) = 195 * (p * w + 1) := by
      calc 195 * (4 * K * 4 * v)
        _ = (80 * K) * (39 * v) := by ac_rfl
        _ = (p + 39) * (4 * p + 5) := by rw [h80, h39]
        _ = p * (4 * p + 161) + 195 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have hp4 : p * (4 * p) = 4 * p * p := by ac_rfl
          have h39_4 : 39 * (4 * p) = 156 * p := by omega
          omega
        _ = p * (195 * w) + 195 := by rw [← h195]
        _ = 195 * (p * w + 1) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have h2' : 4 + v = 5 * w := by omega
  have hs := twin_form1_sound p K 5 4 v w hp (by omega) (by decide) (by decide) (by omega) h1 h2'
  rcases hs with ⟨hx, hy, hz, hesc⟩
  exact ⟨_, _, _, hx, hy, hz, hesc⟩

/-- Theorem 6C (The 68 / 72 Mod-21840 Theorem):
    Among the 72 Mordell-exceptional residue classes modulo `21,840 = 16 * 3 * 5 * 7 * 13`
    (`p % 24 = 1`, `p % 5 ∈ {1, 4}`, `p % 7 ∈ {1, 2, 4}`, `p % 13 ∈ {2, 5, 6, 7, 8, 11}`),
    all 68 classes except the 4 true Mordell reciprocity classes `{2641, 3361, 9601, 15121}`
    (all satisfying `p ≡ 1 (mod 240)` and `p % 13 ∈ {2, 7}`) admit explicit closed-form
    Twin Canonical Erdős–Straus decompositions. In particular, all primes in `RES6` with
    `p % 13 ∈ {5, 6, 8, 11}` are 100% solved unconditionally. -/
theorem ell13_mod21840_68_of_72
    (p : Nat) (hp : 0 < p)
    (hp24 : p % 24 = 1)
    (hp5 : p % 5 = 1 ∨ p % 5 = 4)
    (hp7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)
    (hp13 : p % 13 = 2 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨ p % 13 = 8 ∨ p % 13 = 11)
    (hnot4 : p % 21840 ≠ 2641 ∧ p % 21840 ≠ 3361 ∧ p % 21840 ≠ 9601 ∧ p % 21840 ≠ 15121) :
    ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  rcases hp5 with h5_1 | h5_4
  · -- Case p % 5 = 1 (32 of 36 classes solved):
    have hm240 : p % 240 = 1 ∨ p % 240 = 121 := by clear hnot4 hp7 hp13; omega
    clear hp24 h5_1
    rcases hp13 with h2 | h5 | h6 | h7 | h8 | h11
    · -- p % 13 = 2:
      rcases hp7 with h7_1 | h7_2 | h7_4
      · rcases hm240 with h240_1 | h240_121
        · have hm91 : p % 91 = 15 := by clear hnot4 h240_1; omega
          exact False.elim (hnot4.2.2.2 (crt_240_91 p 15 15121 h240_1 hm91 (by decide)))
        · exact quad_f1_39_branch p hp h240_121 h2
      · rcases hm240 with h240_1 | h240_121
        · have hm91 : p % 91 = 2 := by clear hnot4 h240_1; omega
          exact False.elim (hnot4.1 (crt_240_91 p 2 2641 h240_1 hm91 (by decide)))
        · exact quad_f1_39_branch p hp h240_121 h2
      · clear hnot4
        have hm91 : p % 91 = 67 := by clear hm240; omega
        clear h2 h7_4
        have hdvd : (4 * 91 * 5) ∣ (p * 19 + 1) := ⟨(19 * p + 1) / 1820, by omega⟩
        rcases twin_form1_deg2_engine p 91 5 19 hp (by decide) (by decide) (by decide) ⟨479, by decide⟩ hdvd with
          ⟨_, _, x, y, z, _, _, hx, hy, hz, _, _, hesc⟩
        exact ⟨x, y, z, hx, hy, hz, hesc⟩
    · -- p % 13 = 5:
      clear hnot4 hp7
      let L := (p + 47) / 312
      let v := (p + 39) / 8
      have hs := twin_form2_sound p 2 L 1 v 39 hp (by decide) (by omega) (by decide) (by omega) (by omega) (by omega)
      rcases hs with ⟨hx, hy, hz, hesc⟩
      exact ⟨_, _, _, hx, hy, hz, hesc⟩
    · -- p % 13 = 6:
      clear hnot4 hp7
      let K := (p + 7) / 52
      have hs := twin_form2_sound p K 2 1 13 7 hp (by omega) (by decide) (by decide) (by decide) (by omega) (by decide)
      rcases hs with ⟨hx, hy, hz, hesc⟩
      exact ⟨_, _, _, hx, hy, hz, hesc⟩
    · -- p % 13 = 7:
      rcases hp7 with h7_1 | h7_2 | h7_4
      · rcases hm240 with h240_1 | h240_121
        · have hm91 : p % 91 = 85 := by clear hnot4 h240_1; omega
          exact False.elim (hnot4.2.1 (crt_240_91 p 85 3361 h240_1 hm91 (by decide)))
        · clear hnot4 h7_1
          let L := (p + 71) / 624
          let v := (p + 39) / 16
          have hs := twin_form2_sound p 2 L 2 v 39 hp (by decide) (by omega) (by decide) (by omega) (by omega) (by omega)
          rcases hs with ⟨hx, hy, hz, hesc⟩
          exact ⟨_, _, _, hx, hy, hz, hesc⟩
      · clear hnot4
        have hm91 : p % 91 = 72 := by clear hm240; omega
        clear h7 h7_2
        have hdvd : (4 * 91 * 5) ∣ (p * 479 + 1) := ⟨(479 * p + 1) / 1820, by omega⟩
        rcases twin_form1_deg2_engine p 91 5 479 hp (by decide) (by decide) (by decide) ⟨19, by decide⟩ hdvd with
          ⟨_, _, x, y, z, _, _, hx, hy, hz, _, _, hesc⟩
        exact ⟨x, y, z, hx, hy, hz, hesc⟩
      · rcases hm240 with h240_1 | h240_121
        · have hm91 : p % 91 = 46 := by clear hnot4 h240_1; omega
          exact False.elim (hnot4.2.2.1 (crt_240_91 p 46 9601 h240_1 hm91 (by decide)))
        · clear hnot4 h7_4
          let L := (p + 71) / 624
          let v := (p + 39) / 16
          have hs := twin_form2_sound p 2 L 2 v 39 hp (by decide) (by omega) (by decide) (by omega) (by omega) (by omega)
          rcases hs with ⟨hx, hy, hz, hesc⟩
          exact ⟨_, _, _, hx, hy, hz, hesc⟩
    · -- p % 13 = 8:
      clear hnot4 hp7
      let L := (p + 239) / 1560
      let v := (p + 39) / 40
      have hs := twin_form2_sound p 2 L 5 v 39 hp (by decide) (by omega) (by decide) (by omega) (by omega) (by omega)
      rcases hs with ⟨hx, hy, hz, hesc⟩
      exact ⟨_, _, _, hx, hy, hz, hesc⟩
    · -- p % 13 = 11:
      clear hnot4 hp7
      let K := (7 * p + 1) / 52
      have hs := twin_form1_sound p K 2 1 13 7 hp (by omega) (by decide) (by decide) (by decide) (by omega) (by decide)
      rcases hs with ⟨hx, hy, hz, hesc⟩
      exact ⟨_, _, _, hx, hy, hz, hesc⟩
  · -- Case p % 5 = 4 (36 of 36 classes solved by Theorem 6B!):
    have hp8 : p % 8 = 1 := by clear hnot4 hp7 hp13 h5_4; omega
    exact ell13_mod5_four_esc_complete p hp hp8 h5_4 hp13

/-! ### Section 3: Theorems 7A & 7B — Symbolic Proof of #167 §4 for ALL `ell = 6*k + 1` -/

theorem gcd_one_dvd_self_eq_one (alpha beta : Nat)
    (hgcd : Nat.gcd alpha beta = 1) (hdvd : beta ∣ alpha) :
    beta = 1 := by
  have h1 : beta ∣ Nat.gcd alpha beta := Nat.dvd_gcd hdvd (Nat.dvd_refl beta)
  rw [hgcd] at h1
  exact Nat.eq_one_of_dvd_one h1

theorem j1_mod8_lock
    (p h s r alpha beta : Nat)
    (hp8 : p % 8 = 1) (hr2 : r % 2 = 1)
    (heq : 4 * h * s * r = (h + alpha) * p + beta) :
    (h + alpha + beta) % 8 = (4 * h * s) % 8 := by
  have h1 : (4 * h * s * r) % 8 = (4 * h * s) % 8 := by
    have hr : r = 2 * (r / 2) + 1 := by omega
    conv => lhs; rw [hr]
    rw [Nat.mul_add, Nat.mul_one]
    have : 4 * h * s * (2 * (r / 2)) = 8 * (h * s * (r / 2)) := by
      calc 4 * h * s * (2 * (r / 2))
        _ = (4 * 2) * (h * s * (r / 2)) := by ac_rfl
        _ = 8 * (h * s * (r / 2)) := rfl
    rw [this]
    omega
  have h2 : ((h + alpha) * p + beta) % 8 = (h + alpha + beta) % 8 := by
    have hp : p = 8 * (p / 8) + 1 := by omega
    conv => lhs; rw [hp]
    rw [Nat.mul_add, Nat.mul_one]
    have : (h + alpha) * (8 * (p / 8)) = 8 * ((h + alpha) * (p / 8)) := by ac_rfl
    rw [this]
    omega
  have hm := congrArg (· % 8) heq
  omega

/-- #167 §4 Equality Witness Identity:
    Whenever `(6*k + 5) * c = (2*k + 2) * p + 1` and `8 * (k + 1) * (6*k + 5) * r = (8*k + 7) * p + 1`,
    `e = (2*k + 2)^2 * r` satisfies `4 * e + 1 = (8*k + 7) * c` and yields the closed-form decomposition
    `4 / p = 1 / ((2*k + 2) * r) + 1 / ((6*k + 5) * r) + 1 / (p * (2*k + 2) * (6*k + 5) * r)`. -/
theorem mod6_one_equality_witness_sq
    (k p r c : Nat)
    (hc : (6 * k + 5) * c = (2 * k + 2) * p + 1)
    (heq : 8 * (k + 1) * (6 * k + 5) * r = (8 * k + 7) * p + 1) :
    4 * ((2 * k + 2) * (2 * k + 2) * r) + 1 = (8 * k + 7) * c ∧
    4 * ((2 * k + 2) * r) * ((6 * k + 5) * r) * (p * (2 * k + 2) * (6 * k + 5) * r) =
      p * (((2 * k + 2) * r) * ((6 * k + 5) * r) +
           ((2 * k + 2) * r) * (p * (2 * k + 2) * (6 * k + 5) * r) +
           ((6 * k + 5) * r) * (p * (2 * k + 2) * (6 * k + 5) * r)) := by
  have h8 : 4 * (2 * k + 2) * (6 * k + 5) * r = 8 * (k + 1) * (6 * k + 5) * r := by
    have : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [this]
    calc 4 * (2 * (k + 1)) * (6 * k + 5) * r
      _ = (4 * 2) * (k + 1) * (6 * k + 5) * r := by ac_rfl
      _ = 8 * (k + 1) * (6 * k + 5) * r := rfl
  constructor
  · have hmul : (6 * k + 5) * (4 * ((2 * k + 2) * (2 * k + 2) * r) + 1) =
        (6 * k + 5) * ((8 * k + 7) * c) := by
      have h1 : (6 * k + 5) * (4 * ((2 * k + 2) * (2 * k + 2) * r) + 1) =
          (2 * k + 2) * (4 * (2 * k + 2) * (6 * k + 5) * r) + (6 * k + 5) := by
        rw [Nat.mul_add, Nat.mul_one]
        have : (6 * k + 5) * (4 * ((2 * k + 2) * (2 * k + 2) * r)) =
            (2 * k + 2) * (4 * (2 * k + 2) * (6 * k + 5) * r) := by ac_rfl
        rw [this]
      have h2 : (6 * k + 5) * ((8 * k + 7) * c) = (8 * k + 7) * ((6 * k + 5) * c) := by ac_rfl
      have hsum : (6 * k + 5) + (2 * k + 2) = 8 * k + 7 := by omega
      rw [h1, h8, heq, h2, hc, ← hsum]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]
      ac_rfl
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  · generalize hA : 2 * k + 2 = A
    generalize hB : 6 * k + 5 = B
    have h8AB : 4 * A * B * r = 8 * (k + 1) * (6 * k + 5) * r := by
      rw [← hA, ← hB, h8]
    have hsumAB : B + A = 8 * k + 7 := by omega
    have hlhs : 4 * (A * r) * (B * r) * (p * A * B * r) =
        (4 * A * B * r) * (p * (A * (B * (r * r)))) := by ac_rfl
    have hrhs : p * ((A * r) * (B * r) + (A * r) * (p * A * B * r) + (B * r) * (p * A * B * r)) =
        ((B + A) * p + 1) * (p * (A * (B * (r * r)))) := by
      have ht1 : p * ((A * r) * (B * r)) = 1 * (p * (A * (B * (r * r)))) := by
        rw [Nat.one_mul]; ac_rfl
      have ht2 : p * ((A * r) * (p * A * B * r)) = (A * p) * (p * (A * (B * (r * r)))) := by ac_rfl
      have ht3 : p * ((B * r) * (p * A * B * r)) = (B * p) * (p * (A * (B * (r * r)))) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_add, ht1, ht2, ht3, ← Nat.add_mul, ← Nat.add_mul]
      have hcoef : 1 + A * p + B * p = (B + A) * p + 1 := by rw [Nat.add_mul]; omega
      rw [hcoef]
    rw [hlhs, h8AB, heq, hrhs, hsumAB]

/-- Theorem 7A (Symbolic QR-cofactor sharp lock for ALL `ell = 6*k + 1`, `k >= 2`):
    On `(8*k + 7) * p + 1 <= 8 * (k + 1) * (6*k + 5) * r` (`s * r < p`, `s != 6*k + 1`),
    every QR-cofactor solution (`h ∉ {6k+2, 6k+3, 6k+4, 6k+6}`) uniquely forces
    `(s, alpha, beta, h) = (2*k + 2, 2*k + 2, 1, 6*k + 5)`, exact equality
    `8 * (k + 1) * (6*k + 5) * r = (8*k + 7) * p + 1`, and `(6*k + 5) ∣ (p + 3)`. -/
theorem mod6_one_general_qr_sharp_lock
    (k p c h s r alpha beta : Nat)
    (hk : 2 ≤ k)
    (hp_sq : (6 * k + 5) * (6 * k + 5) < p)
    (hp8 : p % 8 = 1) (hr2 : r % 2 = 1)
    (hr_ge : (8 * k + 7) * p + 1 ≤ 8 * (k + 1) * (6 * k + 5) * r)
    (hs_pos : 1 ≤ s) (hx_lt : s * r < p) (hs_ne : s ≠ 6 * k + 1)
    (ha_dvd : alpha ∣ s) (hb_dvd : beta ∣ s) (hgcd : Nat.gcd alpha beta = 1)
    (hh_lo : 6 * k + 1 ≤ h) (hh_hi : h ≤ 3 * alpha)
    (hh_not_qr : h ≠ 6 * k + 2 ∧ h ≠ 6 * k + 3 ∧ h ≠ 6 * k + 4 ∧ h ≠ 6 * k + 6)
    (hhc : h * c = alpha * p + beta)
    (heq : 4 * h * s * r = (h + alpha) * p + beta) :
    s = 2 * k + 2 ∧ alpha = 2 * k + 2 ∧ beta = 1 ∧ h = 6 * k + 5 ∧
    8 * (k + 1) * (6 * k + 5) * r = (8 * k + 7) * p + 1 ∧ (6 * k + 5) ∣ (p + 3) := by
  -- 1. Show s <= 6*k + 5 from s * r < p and (8*k + 7) * p + 1 <= 8 * (k + 1) * (6*k + 5) * r:
  have hs_hi : s ≤ 6 * k + 5 := by
    by_cases hgt : 6 * k + 6 ≤ s
    · have h1 : (6 * k + 6) * r ≤ s * r := Nat.mul_le_mul_right r hgt
      have h2 : (8 * k + 7) * ((6 * k + 6) * r) < (8 * k + 7) * p :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt h1 hx_lt) (by omega)
      -- Compare 8 * (k + 1) * (6*k + 5) <= (8*k + 7) * (6*k + 6):
      have hcoef : 8 * (k + 1) * (6 * k + 5) ≤ (8 * k + 7) * (6 * k + 6) := by
        have hl : 8 * (k + 1) * (6 * k + 5) = 48 * (k * k) + 88 * k + 40 := by
          have : 8 * (k + 1) = 8 * k + 8 := by omega
          rw [this]
          simp only [Nat.add_mul, Nat.mul_add]
          have hkk : 8 * k * (6 * k) = 48 * (k * k) := by
            calc 8 * k * (6 * k)
              _ = (8 * 6) * (k * k) := by ac_rfl
              _ = 48 * (k * k) := rfl
          omega
        have hr : (8 * k + 7) * (6 * k + 6) = 48 * (k * k) + 90 * k + 42 := by
          simp only [Nat.add_mul, Nat.mul_add]
          have hkk : 8 * k * (6 * k) = 48 * (k * k) := by
            calc 8 * k * (6 * k)
              _ = (8 * 6) * (k * k) := by ac_rfl
              _ = 48 * (k * k) := rfl
          omega
        omega
      have h3 : 8 * (k + 1) * (6 * k + 5) * r ≤ (8 * k + 7) * ((6 * k + 6) * r) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right r hcoef
      omega
    · omega
  have ha_le_s : alpha ≤ s := Nat.le_of_dvd hs_pos ha_dvd
  have hb_le_s : beta ≤ s := Nat.le_of_dvd hs_pos hb_dvd
  have hs_lo : 2 * k + 1 ≤ s := by omega
  have hmod8 := j1_mod8_lock p h s r alpha beta hp8 hr2 heq
  by_cases hs1 : s = 2 * k + 1
  · exfalso
    have ha_eq : alpha = 2 * k + 1 := by omega
    have hb_eq : beta = 1 := by
      apply gcd_one_dvd_self_eq_one alpha beta hgcd
      rw [ha_eq, ← hs1]; exact hb_dvd
    subst hs1 ha_eq hb_eq
    have heven : (4 * h * (2 * k + 1)) % 2 = 0 := by
      have hrew : 4 * h * (2 * k + 1) = 2 * (2 * (h * (2 * k + 1))) := by
        calc 4 * h * (2 * k + 1)
          _ = (2 * 2) * (h * (2 * k + 1)) := by rw [Nat.mul_assoc]
          _ = 2 * (2 * (h * (2 * k + 1))) := by rw [Nat.mul_assoc]
      rw [hrew]; omega
    omega
  · by_cases hs2 : s = 2 * k + 2
    · have ha_eq : alpha = 2 * k + 2 := by
        rcases ha_dvd with ⟨q, hq⟩
        by_cases hq0 : q = 0
        · subst hq0; omega
        · by_cases hq1 : q = 1
          · subst hq1; omega
          · have : alpha * 2 ≤ alpha * q := Nat.mul_le_mul_left alpha (by omega)
            omega
      have hb_eq : beta = 1 := by
        apply gcd_one_dvd_self_eq_one alpha beta hgcd
        rw [ha_eq, ← hs2]; exact hb_dvd
      subst hs2 ha_eq hb_eq
      have hdiv8 : (4 * h * (2 * k + 2)) % 8 = 0 := by
        have hrew : 4 * h * (2 * k + 2) = 8 * (h * (k + 1)) := by
          have : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [this]
          calc 4 * h * (2 * (k + 1))
            _ = (4 * 2) * (h * (k + 1)) := by ac_rfl
            _ = 8 * (h * (k + 1)) := rfl
        rw [hrew]; omega
      have hh_eq : h = 6 * k + 5 := by omega
      subst hh_eq
      have heq_main : 8 * (k + 1) * (6 * k + 5) * r = (8 * k + 7) * p + 1 := by
        have hl : 8 * (k + 1) * (6 * k + 5) * r = 4 * (6 * k + 5) * (2 * k + 2) * r := by
          have : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [this]
          calc 8 * (k + 1) * (6 * k + 5) * r
            _ = (4 * 2) * (k + 1) * (6 * k + 5) * r := rfl
            _ = 4 * (6 * k + 5) * (2 * (k + 1)) * r := by ac_rfl
        have hr : (6 * k + 5 + (2 * k + 2)) * p + 1 = (8 * k + 7) * p + 1 := by
          have : 6 * k + 5 + (2 * k + 2) = 8 * k + 7 := by omega
          rw [this]
        rw [hl, heq, hr]
      -- Deduce `(6*k + 5) ∣ (p + 3)` from `(6*k + 5) * c = (2*k + 2) * p + 1`:
      -- Notice `3 * ((6*k + 5) * c) = (6*k + 6) * p + 3 = (6*k + 5) * p + (p + 3)`, so `p + 3 = (6*k + 5) * (3*c - p)`!
      have hdvd_p3 : (6 * k + 5) ∣ (p + 3) := by
        have h3hc : 3 * ((6 * k + 5) * c) = (6 * k + 5) * p + (p + 3) := by
          rw [hhc, Nat.mul_add, Nat.mul_one]
          have : 3 * ((2 * k + 2) * p) = ((6 * k + 5) + 1) * p := by
            have h3 : 3 * (2 * k + 2) = (6 * k + 5) + 1 := by omega
            rw [← Nat.mul_assoc, h3]
          rw [this, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        have h3_rew : 3 * ((6 * k + 5) * c) = (6 * k + 5) * (3 * c) := by ac_rfl
        rw [h3_rew] at h3hc
        have hle_pc : p ≤ 3 * c := by
          by_cases hgt : 3 * c < p
          · have : (6 * k + 5) * (3 * c) < (6 * k + 5) * p := Nat.mul_lt_mul_of_pos_left hgt (by omega)
            omega
          · omega
        refine ⟨3 * c - p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨rfl, rfl, rfl, rfl, heq_main, hdvd_p3⟩
    · -- Case s >= 2*k + 3: contradiction!
      exfalso
      have hs3 : 2 * k + 3 ≤ s := by omega
      let C := (2 * k + 2) * (6 * k + 5)
      -- Scale `(8*k + 7)*p + 1 <= 8*(k + 1)*(6*k + 5)*r` by `h * s`:
      have hscaled : (8 * k + 7) * (h * s) * p + h * s ≤ C * h * p + C * alpha * p + C * beta := by
        have hmul := Nat.mul_le_mul_left (h * s) hr_ge
        have hl : (h * s) * ((8 * k + 7) * p + 1) = (8 * k + 7) * (h * s) * p + h * s := by
          rw [Nat.mul_add, Nat.mul_one]
          have : (h * s) * ((8 * k + 7) * p) = (8 * k + 7) * (h * s) * p := by ac_rfl
          rw [this]
        have hr1 : (h * s) * (8 * (k + 1) * (6 * k + 5) * r) = C * (4 * h * s * r) := by
          dsimp only [C]
          have : 8 * (k + 1) = 4 * (2 * k + 2) := by omega
          rw [this]
          ac_rfl
        have hr2' : C * ((h + alpha) * p + beta) = C * h * p + C * alpha * p + C * beta := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        rw [hl, hr1, heq, hr2'] at hmul
        exact hmul
      have ha_bd : C * alpha * p ≤ C * s * p :=
        Nat.mul_le_mul_right p (Nat.mul_le_mul_left C ha_le_s)
      have hb_bd : C * beta < (2 * k + 2) * p := by
        have h1 : C * beta ≤ (2 * k + 2) * ((6 * k + 5) * (6 * k + 5)) := by
          have hle : beta ≤ 6 * k + 5 := Nat.le_trans hb_le_s hs_hi
          calc C * beta
            _ ≤ C * (6 * k + 5) := Nat.mul_le_mul_left C hle
            _ = (2 * k + 2) * ((6 * k + 5) * (6 * k + 5)) := Nat.mul_assoc _ _ _
        have h2 : (2 * k + 2) * ((6 * k + 5) * (6 * k + 5)) < (2 * k + 2) * p :=
          Nat.mul_lt_mul_of_pos_left hp_sq (by omega)
        omega
      -- Monotonicity + cubic cancellation for `C * h + C * s + (2*k + 2) <= (8*k + 7) * (h * s)`:
      have hgap : C * h + C * s + (2 * k + 2) ≤ (8 * k + 7) * (h * s) := by
        let dh := h - (6 * k + 1)
        let ds := s - (2 * k + 3)
        have hdh : h = (6 * k + 1) + dh := by omega
        have hds : s = (2 * k + 3) + ds := by omega
        -- Base inequality at (6*k + 1, 2*k + 3):
        have hbase : C * (6 * k + 1) + C * (2 * k + 3) + (2 * k + 2) ≤ (8 * k + 7) * ((6 * k + 1) * (2 * k + 3)) := by
          let U := 12 * (k * k)
          have hC_U : C = U + 22 * k + 10 := by
            dsimp only [C, U]
            simp only [Nat.add_mul, Nat.mul_add]
            have hkk : 2 * k * (6 * k) = 12 * (k * k) := by
              calc 2 * k * (6 * k)
                _ = (2 * 6) * (k * k) := by ac_rfl
                _ = 12 * (k * k) := rfl
            omega
          have hP_U : (6 * k + 1) * (2 * k + 3) = U + 20 * k + 3 := by
            dsimp only [U]
            simp only [Nat.add_mul, Nat.mul_add]
            have hkk : 6 * k * (2 * k) = 12 * (k * k) := by
              calc 6 * k * (2 * k)
                _ = (6 * 2) * (k * k) := by ac_rfl
                _ = 12 * (k * k) := rfl
            omega
          have hl_exp : C * (6 * k + 1) + C * (2 * k + 3) + (2 * k + 2) =
              U * (8 * k + 4) + 176 * (k * k) + 170 * k + 42 := by
            have hsum : C * (6 * k + 1) + C * (2 * k + 3) = C * (8 * k + 4) := by
              rw [← Nat.mul_add]
              have : (6 * k + 1) + (2 * k + 3) = 8 * k + 4 := by omega
              rw [this]
            rw [hsum, hC_U]
            simp only [Nat.add_mul, Nat.mul_add]
            have hkk : 22 * k * (8 * k) = 176 * (k * k) := by
              calc 22 * k * (8 * k)
                _ = (22 * 8) * (k * k) := by ac_rfl
                _ = 176 * (k * k) := rfl
            omega
          have hr_exp : (8 * k + 7) * ((6 * k + 1) * (2 * k + 3)) =
              U * (8 * k + 4) + 196 * (k * k) + 164 * k + 21 := by
            rw [hP_U, Nat.mul_comm (8 * k + 7)]
            have hsplit : U * (8 * k + 7) = U * (8 * k + 4) + 36 * (k * k) := by
              have : 8 * k + 7 = (8 * k + 4) + 3 := by omega
              rw [this, Nat.mul_add]
              have h3U : U * 3 = 36 * (k * k) := by dsimp only [U]; omega
              rw [h3U]
            have hrem : (20 * k + 3) * (8 * k + 7) = 160 * (k * k) + 164 * k + 21 := by
              simp only [Nat.add_mul, Nat.mul_add]
              have hkk : 20 * k * (8 * k) = 160 * (k * k) := by
                calc 20 * k * (8 * k)
                  _ = (20 * 8) * (k * k) := by ac_rfl
                  _ = 160 * (k * k) := rfl
              omega
            rw [Nat.add_mul, Nat.add_mul, hsplit]
            have hsum_r : (20 * k) * (8 * k + 7) + 3 * (8 * k + 7) = (20 * k + 3) * (8 * k + 7) :=
              (Nat.add_mul _ _ _).symm
            omega
          have hkk_lo1 : 4 ≤ k * k := Nat.mul_le_mul hk hk
          have hkk_lo2 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
          omega
        -- Slopes in dh and ds:
        have hslope_h : C ≤ (8 * k + 7) * (2 * k + 3) := by
          dsimp only [C]
          simp only [Nat.add_mul, Nat.mul_add]
          have h1 : 2 * k * (6 * k) = 12 * (k * k) := by
            calc 2 * k * (6 * k)
              _ = (2 * 6) * (k * k) := by ac_rfl
              _ = 12 * (k * k) := rfl
          have h2 : 8 * k * (2 * k) = 16 * (k * k) := by
            calc 8 * k * (2 * k)
              _ = (8 * 2) * (k * k) := by ac_rfl
              _ = 16 * (k * k) := rfl
          omega
        have hslope_s : C ≤ (8 * k + 7) * (6 * k + 1) := by
          dsimp only [C]
          simp only [Nat.add_mul, Nat.mul_add]
          have h1 : 2 * k * (6 * k) = 12 * (k * k) := by
            calc 2 * k * (6 * k)
              _ = (2 * 6) * (k * k) := by ac_rfl
              _ = 12 * (k * k) := rfl
          have h2 : 8 * k * (6 * k) = 48 * (k * k) := by
            calc 8 * k * (6 * k)
              _ = (8 * 6) * (k * k) := by ac_rfl
              _ = 48 * (k * k) := rfl
          omega
        have hdh_le : C * dh ≤ ((8 * k + 7) * (2 * k + 3)) * dh := Nat.mul_le_mul_right dh hslope_h
        have hds_le : C * ds ≤ ((8 * k + 7) * (6 * k + 1)) * ds := Nat.mul_le_mul_right ds hslope_s
        rw [hdh, hds]
        have hrhs_exp : (8 * k + 7) * (((6 * k + 1) + dh) * ((2 * k + 3) + ds)) =
            (8 * k + 7) * ((6 * k + 1) * (2 * k + 3)) +
            ((8 * k + 7) * (2 * k + 3)) * dh +
            ((8 * k + 7) * (6 * k + 1)) * ds +
            (8 * k + 7) * (dh * ds) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          ac_rfl
        have hlhs_exp : C * ((6 * k + 1) + dh) + C * ((2 * k + 3) + ds) + (2 * k + 2) =
            (C * (6 * k + 1) + C * (2 * k + 3) + (2 * k + 2)) + C * dh + C * ds := by
          simp only [Nat.mul_add, Nat.add_assoc]
          ac_rfl
        omega
      have hgap_p : C * h * p + C * s * p + (2 * k + 2) * p ≤ (8 * k + 7) * (h * s) * p := by
        have hm := Nat.mul_le_mul_right p hgap
        rw [Nat.add_mul, Nat.add_mul] at hm
        exact hm
      omega

/-- Symbolic QNR branch `s = 6*k + 5` reductions for ALL `k >= 2`:
    When `4 * (6*k + 5) * r = p + c`, `(6*k + 5)^2 < p`, `(8*k + 7)*p + 1 <= 8*(k+1)*(6*k + 5)*r`,
    `c % 4 = 3`, and `gcd (6*k + 5) c = 1`:
    (1) `e = 6*k + 5` fails;
    (2) `e = (6*k + 5) * r` fails;
    (3) `e = (6*k + 5) * r^2` succeeds iff `c ∣ p^2 + 4 * (6*k + 5)`. -/
theorem mod6_one_s_plus4_qnr_reductions
    (k p c r : Nat)
    (hk : 2 ≤ k) (hp_sq : (6 * k + 5) * (6 * k + 5) < p)
    (hx : 4 * (6 * k + 5) * r = p + c)
    (hr_ge : (8 * k + 7) * p + 1 ≤ 8 * (k + 1) * (6 * k + 5) * r)
    (hc4 : c % 4 = 3) (hgcd_q : Nat.gcd (6 * k + 5) c = 1) :
    ¬(c ∣ (4 * (6 * k + 5) + 1)) ∧
    ¬(c ∣ (4 * ((6 * k + 5) * r) + 1)) ∧
    ((c ∣ (4 * ((6 * k + 5) * r * r) + 1)) ↔ (c ∣ (p * p + 4 * (6 * k + 5)))) := by
  -- Deduce `2 * p + 1 < c` from `8 * (k + 1) * (6*k + 5) * r = (2*k + 2) * (p + c)`:
  have hpc_big : (6 * k + 5) * p + 1 ≤ (2 * k + 2) * c := by
    have hrew : 8 * (k + 1) * (6 * k + 5) * r = (2 * k + 2) * (4 * (6 * k + 5) * r) := by
      have : 8 * (k + 1) = (2 * k + 2) * 4 := by omega
      rw [this]
      ac_rfl
    rw [hrew, hx, Nat.mul_add] at hr_ge
    have hsplit : (8 * k + 7) * p = (2 * k + 2) * p + (6 * k + 5) * p := by
      have : 8 * k + 7 = (2 * k + 2) + (6 * k + 5) := by omega
      rw [this, Nat.add_mul]
    omega
  have hc_gt_2p : 2 * p < c := by
    by_cases hle : c ≤ 2 * p
    · have h1 : (2 * k + 2) * c ≤ (2 * k + 2) * (2 * p) := Nat.mul_le_mul_left (2 * k + 2) hle
      have h2 : (2 * k + 2) * (2 * p) = (4 * k + 4) * p := by
        have : (2 * k + 2) * 2 = 4 * k + 4 := by omega
        rw [← Nat.mul_assoc, this]
      have h3 : (4 * k + 4) * p ≤ (6 * k + 5) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    have hlt_p : 4 * (6 * k + 5) + 1 < (6 * k + 5) * (6 * k + 5) := by
      have : 5 * (6 * k + 5) ≤ (6 * k + 5) * (6 * k + 5) := Nat.mul_le_mul_right (6 * k + 5) (by omega)
      omega
    omega
  · intro ⟨m, hm⟩
    have hrew : 4 * ((6 * k + 5) * r) + 1 = p + c + 1 := by
      have : 4 * ((6 * k + 5) * r) = 4 * (6 * k + 5) * r := (Nat.mul_assoc _ _ _).symm
      omega
    by_cases hm0 : m = 0
    · subst hm0; omega
    · by_cases hm1 : m = 1
      · subst hm1; omega
      · have h2c : c * 2 ≤ c * m := Nat.mul_le_mul_left c (by omega)
        omega
  · let Q4 := 4 * (6 * k + 5)
    have hid : Q4 * (4 * ((6 * k + 5) * r * r) + 1) = (p * p + Q4) + c * (2 * p + c) := by
      calc Q4 * (4 * ((6 * k + 5) * r * r) + 1)
        _ = (4 * (6 * k + 5) * r) * (4 * (6 * k + 5) * r) + Q4 := by
          dsimp only [Q4]
          rw [Nat.mul_add, Nat.mul_one]
          have : 4 * (6 * k + 5) * (4 * ((6 * k + 5) * r * r)) =
              (4 * (6 * k + 5) * r) * (4 * (6 * k + 5) * r) := by ac_rfl
          rw [this]
        _ = (p + c) * (p + c) + Q4 := by rw [hx]
        _ = (p * p + Q4) + c * (2 * p + c) := by
          have htwo : 2 * p = p + p := Nat.two_mul p
          rw [htwo]
          simp only [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
          ac_rfl
    have hgcd4 : c.Coprime 4 := by
      change Nat.gcd c 4 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec 4 c, hc4]
      decide
    have hgcdQ4 : c.Coprime Q4 := by
      dsimp only [Q4]
      have hq : c.Coprime (6 * k + 5) := by
        change Nat.gcd c (6 * k + 5) = 1
        rw [Nat.gcd_comm]; exact hgcd_q
      exact Nat.Coprime.mul_right hgcd4 hq
    constructor
    · intro ⟨u, hu⟩
      rw [hu] at hid
      have hrew : p * p + Q4 = c * (Q4 * u - (2 * p + c)) := by
        have h1 : Q4 * (c * u) = c * (Q4 * u) := by ac_rfl
        rw [h1] at hid
        have hle2 : 2 * p + c ≤ Q4 * u := by
          by_cases hgt : Q4 * u < 2 * p + c
          · have : c * (Q4 * u) < c * (2 * p + c) := Nat.mul_lt_mul_of_pos_left hgt (by omega)
            omega
          · omega
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨Q4 * u - (2 * p + c), hrew⟩
    · intro ⟨u, hu⟩
      have hdvd_prod : c ∣ Q4 * (4 * ((6 * k + 5) * r * r) + 1) := by
        refine ⟨u + (2 * p + c), ?_⟩
        rw [hid, hu, ← Nat.mul_add]
      exact Nat.Coprime.dvd_of_dvd_mul_left hgcdQ4 hdvd_prod

/-- Theorem 7B (Composite `ell + 4` Jump Theorem for `#167` §4):
    Whenever `ell = 6*k + 1` (`k >= 5`, e.g. `ell = 31, 61, 73`) has `ell + 4 = 6*k + 5` composite
    (so `6*k + 5` is QR mod `p`, hence `h != 6*k + 5` and all `s <= 6*k + 6, s != 6*k + 1` are QR),
    and `6*k + 8 = 2*(3*k + 4)` is also QR (`h != 6*k + 8`), the zero-free region jumps all the way
    to `(6*k + 7) * r >= p` (`(ell + 6) * r >= p`). -/
theorem mod6_one_composite_plus_six_zero_free
    (k p h s r alpha beta : Nat)
    (hk : 5 ≤ k)
    (hp_sq : (6 * k + 7) * (6 * k + 7) < p)
    (hp8 : p % 8 = 1) (hr2 : r % 2 = 1)
    (hr_ge : p ≤ (6 * k + 7) * r)
    (hs_pos : 1 ≤ s) (hx_lt : s * r < p) (hs_ne : s ≠ 6 * k + 1)
    (ha_dvd : alpha ∣ s) (hb_dvd : beta ∣ s) (hgcd : Nat.gcd alpha beta = 1)
    (hh_lo : 6 * k + 1 ≤ h) (hh_hi : h ≤ 3 * alpha)
    (hh_not_qr : h ≠ 6 * k + 2 ∧ h ≠ 6 * k + 3 ∧ h ≠ 6 * k + 4 ∧
                 h ≠ 6 * k + 5 ∧ h ≠ 6 * k + 6 ∧ h ≠ 6 * k + 8)
    (heq : 4 * h * s * r = (h + alpha) * p + beta) :
    False := by
  have hs_hi : s ≤ 6 * k + 6 := by
    by_cases hgt : 6 * k + 7 ≤ s
    · have : (6 * k + 7) * r ≤ s * r := Nat.mul_le_mul_right r hgt
      omega
    · omega
  have ha_le_s : alpha ≤ s := Nat.le_of_dvd hs_pos ha_dvd
  have hb_le_s : beta ≤ s := Nat.le_of_dvd hs_pos hb_dvd
  have hs_lo : 2 * k + 1 ≤ s := by omega
  have hmod8 := j1_mod8_lock p h s r alpha beta hp8 hr2 heq
  by_cases hs1 : s = 2 * k + 1
  · have ha_eq : alpha = 2 * k + 1 := by omega
    have hb_eq : beta = 1 := by
      apply gcd_one_dvd_self_eq_one alpha beta hgcd
      rw [ha_eq, ← hs1]; exact hb_dvd
    subst hs1 ha_eq hb_eq
    have heven : (4 * h * (2 * k + 1)) % 2 = 0 := by
      have hrew : 4 * h * (2 * k + 1) = 2 * (2 * (h * (2 * k + 1))) := by
        calc 4 * h * (2 * k + 1)
          _ = (2 * 2) * (h * (2 * k + 1)) := by rw [Nat.mul_assoc]
          _ = 2 * (2 * (h * (2 * k + 1))) := by rw [Nat.mul_assoc]
      rw [hrew]; omega
    omega
  · by_cases hs2 : s = 2 * k + 2
    · -- At s = 2*k + 2: alpha = 2*k + 2, beta = 1, h in {6k+1 .. 6k+6}, and h != 6k+5 NOW KILLS IT COMPLETELY!
      have ha_eq : alpha = 2 * k + 2 := by
        rcases ha_dvd with ⟨q, hq⟩
        by_cases hq0 : q = 0
        · subst hq0; omega
        · by_cases hq1 : q = 1
          · subst hq1; omega
          · have : alpha * 2 ≤ alpha * q := Nat.mul_le_mul_left alpha (by omega)
            omega
      have hb_eq : beta = 1 := by
        apply gcd_one_dvd_self_eq_one alpha beta hgcd
        rw [ha_eq, ← hs2]; exact hb_dvd
      subst hs2 ha_eq hb_eq
      have hdiv8 : (4 * h * (2 * k + 2)) % 8 = 0 := by
        have hrew : 4 * h * (2 * k + 2) = 8 * (h * (k + 1)) := by
          have : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [this]
          calc 4 * h * (2 * (k + 1))
            _ = (4 * 2) * (h * (k + 1)) := by ac_rfl
            _ = 8 * (h * (k + 1)) := rfl
        rw [hrew]; omega
      omega
    · by_cases hs3 : s = 2 * k + 3
      · -- At s = 2*k + 3 (odd): proper divisor <= (2*k + 3)/3 => 3*alpha <= 2*k + 3 < 6*k + 1!
        have ha_eq : alpha = 2 * k + 3 := by
          rcases ha_dvd with ⟨q, hq⟩
          by_cases hq0 : q = 0
          · subst hq0; omega
          · by_cases hq1 : q = 1
            · subst hq1; omega
            · by_cases hq2 : q = 2
              · subst hq2; omega
              · have : alpha * 3 ≤ alpha * q := Nat.mul_le_mul_left alpha (by omega)
                omega
        have hb_eq : beta = 1 := by
          apply gcd_one_dvd_self_eq_one alpha beta hgcd
          rw [ha_eq, ← hs3]; exact hb_dvd
        subst hs3 ha_eq hb_eq
        -- Parity forces h even in [6*k + 1 .. 6*k + 9], i.e. {6k+2, 6k+4, 6k+6, 6k+8}, all excluded!
        have heven : (4 * h * (2 * k + 3)) % 2 = 0 := by
          have hrew : 4 * h * (2 * k + 3) = 2 * (2 * (h * (2 * k + 3))) := by
            calc 4 * h * (2 * k + 3)
              _ = (2 * 2) * (h * (2 * k + 3)) := by rw [Nat.mul_assoc]
              _ = 2 * (2 * (h * (2 * k + 3))) := by rw [Nat.mul_assoc]
          rw [hrew]; omega
        omega
      · -- Case s >= 2*k + 4:
        have hs4 : 2 * k + 4 ≤ s := by omega
        have hmul : 4 * (h * s) * p ≤ (6 * k + 7) * h * p + (6 * k + 7) * alpha * p + (6 * k + 7) * beta := by
          have h1 : 4 * (h * s) * p ≤ 4 * (h * s) * ((6 * k + 7) * r) :=
            Nat.mul_le_mul_left (4 * (h * s)) hr_ge
          have h2 : 4 * (h * s) * ((6 * k + 7) * r) = (6 * k + 7) * (4 * h * s * r) := by ac_rfl
          have h3 : (6 * k + 7) * ((h + alpha) * p + beta) =
              (6 * k + 7) * h * p + (6 * k + 7) * alpha * p + (6 * k + 7) * beta := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          rw [h2, heq, h3] at h1
          exact h1
        have ha_bd : (6 * k + 7) * alpha * p ≤ (6 * k + 7) * s * p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul_left (6 * k + 7) ha_le_s)
        have hb_bd : (6 * k + 7) * beta < p := by
          have h1 : (6 * k + 7) * beta ≤ (6 * k + 7) * (6 * k + 6) :=
            Nat.mul_le_mul_left (6 * k + 7) (Nat.le_trans hb_le_s hs_hi)
          have h2 : (6 * k + 7) * (6 * k + 6) < (6 * k + 7) * (6 * k + 7) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        have hgap : (6 * k + 7) * h + (6 * k + 7) * s + 1 ≤ 4 * (h * s) := by
          let dh := h - (6 * k + 1)
          let ds := s - (2 * k + 4)
          have hdh : h = (6 * k + 1) + dh := by omega
          have hds : s = (2 * k + 4) + ds := by omega
          have hbase : (6 * k + 7) * (6 * k + 1) + (6 * k + 7) * (2 * k + 4) + 1 ≤
              4 * ((6 * k + 1) * (2 * k + 4)) := by
            have hl : (6 * k + 7) * (6 * k + 1) + (6 * k + 7) * (2 * k + 4) + 1 =
                48 * (k * k) + 86 * k + 36 := by
              have hsum : (6 * k + 7) * (6 * k + 1) + (6 * k + 7) * (2 * k + 4) =
                  (6 * k + 7) * (8 * k + 5) := by
                rw [← Nat.mul_add]
                have : (6 * k + 1) + (2 * k + 4) = 8 * k + 5 := by omega
                rw [this]
              rw [hsum]
              simp only [Nat.add_mul, Nat.mul_add]
              have hkk : 6 * k * (8 * k) = 48 * (k * k) := by
                calc 6 * k * (8 * k)
                  _ = (6 * 8) * (k * k) := by ac_rfl
                  _ = 48 * (k * k) := rfl
              omega
            have hr : 4 * ((6 * k + 1) * (2 * k + 4)) = 48 * (k * k) + 104 * k + 16 := by
              simp only [Nat.add_mul, Nat.mul_add]
              have hkk : 4 * (6 * k * (2 * k)) = 48 * (k * k) := by
                calc 4 * (6 * k * (2 * k))
                  _ = (4 * 6 * 2) * (k * k) := by ac_rfl
                  _ = 48 * (k * k) := rfl
              omega
            omega
          have hdh_le : (6 * k + 7) * dh ≤ (4 * (2 * k + 4)) * dh :=
            Nat.mul_le_mul_right dh (by omega)
          have hds_le : (6 * k + 7) * ds ≤ (4 * (6 * k + 1)) * ds :=
            Nat.mul_le_mul_right ds (by omega)
          rw [hdh, hds]
          have hrhs_exp : 4 * (((6 * k + 1) + dh) * ((2 * k + 4) + ds)) =
              4 * ((6 * k + 1) * (2 * k + 4)) + (4 * (2 * k + 4)) * dh +
              (4 * (6 * k + 1)) * ds + 4 * (dh * ds) := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            ac_rfl
          have hlhs_exp : (6 * k + 7) * ((6 * k + 1) + dh) + (6 * k + 7) * ((2 * k + 4) + ds) + 1 =
              ((6 * k + 7) * (6 * k + 1) + (6 * k + 7) * (2 * k + 4) + 1) +
              (6 * k + 7) * dh + (6 * k + 7) * ds := by
            simp only [Nat.mul_add, Nat.add_assoc]
            ac_rfl
          omega
        have hgap_p : (6 * k + 7) * h * p + (6 * k + 7) * s * p + p ≤ 4 * (h * s) * p := by
          have hm := Nat.mul_le_mul_right p hgap
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hm
          exact hm
        omega

/-- General `#167` §4 / `#168` Transfer Lemma:
    Whenever `b % 12 = 11` (`b >= 11`), `p > 3 * b`, `p % 12 = 1`, and `b ∣ (p + 3)`,
    `x = (p + b) / 4` satisfies `3 ∣ x` and `b ∣ (4 * (x / 3) + 1)` (Type I witness `e = x / 3`). -/
theorem transfer_mod12_eleven_plus3
    (p b : Nat) (hb12 : b % 12 = 11) (hp12 : p % 12 = 1) (hp_gt : 3 * b < p) (hb_dvd : b ∣ (p + 3)) :
    (p + b) % 4 = 0 ∧
    0 < ((p + b) / 4) / 3 ∧
    3 ∣ ((p + b) / 4) ∧
    b ∣ (4 * (((p + b) / 4) / 3) + 1) := by
  rcases hb_dvd with ⟨m, hm⟩
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hdiv12 : 12 * (((p + b) / 4) / 3) = p + b := by omega
  -- Notice `3 * (4 * (((p + b) / 4) / 3) + 1) = (p + 3) + b = b * (m + 1)`, and `gcd b 3 = 1`!
  have h3mul : b ∣ 3 * (4 * (((p + b) / 4) / 3) + 1) := by
    refine ⟨m + 1, ?_⟩
    rw [Nat.mul_add b m 1, Nat.mul_one, ← hm]
    generalize ((p + b) / 4) / 3 = q at hdiv12 ⊢
    omega
  have hcop3 : b.Coprime 3 := by
    change Nat.gcd b 3 = 1
    have hb3 : b % 3 = 2 := by omega
    rw [Nat.gcd_comm, Nat.gcd_rec 3 b, hb3]
    decide
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop3 h3mul

/-! ### Section 4: Theorem 8A Sign Exclusivity & Concrete New Witnesses (`#167` §5, `#171`) -/

/-- Theorem 8A Sign Exclusivity:
    When `b` is odd (`b.Coprime 2`) and `b ∣ (d * d - X * X)` (same element in `(Z/bZ)^× / {±1}`),
    if `¬(b ∣ (d - X))` and `¬(b ∣ (X - d))` (forced when `(d/b) = +1 ≠ -1 = (X/b)`),
    and `b` is prime (`∀ u v, b ∣ u * v → b ∣ u ∨ b ∣ v`), then `b ∣ (X + d)`. -/
theorem quotient_sign_exclusivity
    (b X d : Nat)
    (hb_prime : ∀ u v : Nat, b ∣ u * v → b ∣ u ∨ b ∣ v)
    (hdiff_sq : (X ≤ d ∧ b ∣ (d - X) * (d + X)) ∨ (d ≤ X ∧ b ∣ (X - d) * (X + d)))
    (hnot_pos : ¬(b ∣ (d - X)) ∧ ¬(b ∣ (X - d))) :
    b ∣ (X + d) := by
  rcases hdiff_sq with ⟨_, hdvd⟩ | ⟨_, hdvd⟩
  · rcases hb_prime (d - X) (d + X) hdvd with h1 | h2
    · exact False.elim (hnot_pos.1 h1)
    · rw [Nat.add_comm]; exact h2
  · rcases hb_prime (X - d) (X + d) hdvd with h1 | h2
    · exact False.elim (hnot_pos.2 h1)
    · exact h2

/-- `#167` §5 New `q < p` (`q ∈ V_p`) prime-`r` witness for `ell = 13, s = 17, 408*r > 23*p + 1`:
    `p = 173,593,785,289`, `q = 173,579,425,193 < p` (`t = 1, c = 3*q`), `r = 10,210,765,601`
    (`p / r ≈ 17.001055 < 408 / 23`). -/
theorem witness_173593785289_Vp_gt_23_408 :
    let p := 173593785289
    let q := 173579425193
    let c := 3 * q
    let r := 10210765601
    let x := 17 * r
    let y := 57865791870
    let z := 102568588853618841244571451008430
    q < p ∧
    4 * x = p + c ∧
    p < 3 * c ∧ c < 3 * p ∧
    23 * p + 1 < 408 * r ∧
    (p * p + 68) % c = 0 ∧
    (4 * (17 * r * r) + 1) % c = 0 ∧
    4 * x * y * z = p * (x * y + x * z + y * z) := by decide

/-- `#171` Smaller Window Witness on `p = 167,235,119,209`:
    `13 -7-> 19 -9-> 59` (`59^3 < p`), where `X_59 = (p + 59) / 4 = 7 * 9033 * 661207`
    and `9033 + 661207 = 670240 = 59 * 11360` (`k = 7`, Type II witness `d = 7 * 9033^2 = 571,165,623`). -/
theorem witness_167235119209_b59_k7 :
    let p := 167235119209
    let X59 := (p + 59) / 4
    (p + 39 * 7 * 7) % (4 * 19) = 0 ∧
    (p + 19 * 9 * 9) % (4 * 59) = 0 ∧
    59 * 59 * 59 ≤ p ∧
    X59 = 7 * 9033 * 661207 ∧
    (9033 + 661207) % 59 = 0 ∧
    (X59 * X59) % 571165623 = 0 ∧
    (X59 + 571165623) % 59 = 0 := by decide

/-! ### Section 5: Grand Unification of #172–#185 — Canonical Invariants, Shift-Ratio Bijection, Dual-Shift Law, & Salez (14a)/(15d) -/

/-- Intrinsic GCD Invariants of Twin Canonical Form I & II (resolving `#178` / `#182` §1 in full generality):
    Whenever `u.Coprime v` and `u + v = L * w`, both `L.Coprime u` and `L.Coprime v` hold, and the triple
    `(alpha, beta, gamma) = (K * L * u, K * L * v, K * u * v)` recovers `K = gcd(gcd(alpha, beta), gamma)`
    and `K * L = gcd(alpha, beta)` as intrinsic arithmetic invariants. Consequently, if `gcd(L, K) > 1`
    (i.e. `gcd(C, D) > 1` in Salez `(14a)` or `(15d)`), no tuple with `gcd(L', K') = 1` can realize
    the same triple of denominators. -/
theorem twin_canonical_gcd_invariants
    (K L u v w : Nat)
    (huv : u.Coprime v) (hsum : u + v = L * w) :
    L.Coprime u ∧
    L.Coprime v ∧
    Nat.gcd (K * L * u) (K * L * v) = K * L ∧
    Nat.gcd (Nat.gcd (K * L * u) (K * L * v)) (K * u * v) = K := by
  have hLu : L.Coprime u := by
    have hd_Lw : Nat.gcd L u ∣ L * w := Nat.dvd_trans (Nat.gcd_dvd_left L u) ⟨w, rfl⟩
    rw [← hsum] at hd_Lw
    rcases hd_Lw with ⟨a, ha⟩
    rcases Nat.gcd_dvd_right L u with ⟨b, hb⟩
    have hd_v : Nat.gcd L u ∣ v := by
      refine ⟨a - b, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hd_1 : Nat.gcd L u ∣ Nat.gcd u v := Nat.dvd_gcd (Nat.gcd_dvd_right L u) hd_v
    rw [huv] at hd_1
    exact Nat.eq_one_of_dvd_one hd_1
  have hLv : L.Coprime v := by
    have hd_Lw : Nat.gcd L v ∣ L * w := Nat.dvd_trans (Nat.gcd_dvd_left L v) ⟨w, rfl⟩
    rw [← hsum] at hd_Lw
    rcases hd_Lw with ⟨a, ha⟩
    rcases Nat.gcd_dvd_right L v with ⟨b, hb⟩
    have hd_u : Nat.gcd L v ∣ u := by
      refine ⟨a - b, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hd_1 : Nat.gcd L v ∣ Nat.gcd u v := Nat.dvd_gcd hd_u (Nat.gcd_dvd_right L v)
    rw [huv] at hd_1
    exact Nat.eq_one_of_dvd_one hd_1
  have hgcd_ab : Nat.gcd (K * L * u) (K * L * v) = K * L := by
    rw [Nat.gcd_mul_left, huv, Nat.mul_one]
  refine ⟨hLu, hLv, hgcd_ab, ?_⟩
  rw [hgcd_ab, Nat.mul_assoc K u v, Nat.gcd_mul_left]
  have hLuv : L.Coprime (u * v) := Nat.Coprime.mul_right hLu hLv
  rw [hLuv, Nat.mul_one]

/-- Exact equivalence between `#175`/`#184` Type II shift-ratio `(c, s, t)` (`4 * X = p + c`, `X = K * s * t`,
    `s + t = L * c`) and Twin Canonical Form II (`u = s, v = t, w = c`, complexity `s * t = u * v`). -/
theorem type2_shift_iff_twin_form2
    (p K L s t c X : Nat)
    (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (hX : 4 * X = p + c) (hfac : X = K * s * t) (hsum : s + t = L * c) :
    4 * K * s * t = p + c ∧
    4 * X * (p * K * L * s) * (p * K * L * t) =
      p * (X * (p * K * L * s) + X * (p * K * L * t) + (p * K * L * s) * (p * K * L * t)) := by
  have h1 : 4 * K * s * t = p + c := by
    calc 4 * K * s * t
      _ = 4 * (K * s * t) := by ac_rfl
      _ = 4 * X := by rw [← hfac]
      _ = p + c := hX
  have hsnd := twin_form2_sound p K L s t c hp hK hL hs ht h1 hsum
  rcases hsnd with ⟨_, _, _, hesc⟩
  rw [← hfac] at hesc
  exact ⟨h1, hesc⟩

/-- Exact map from `#175`/`#180` Type I shift-ratio `(c, s, t)` (`4 * K * s * t = p + c`, `c * v = p * s + t`,
    `c.Coprime t`) into Twin Canonical Form I (`L = t, u = s, v = (p*s + t)/c, w = (4*K*s^2 + 1)/c`). -/
theorem type1_shift_to_twin_form1
    (p K s t c v : Nat)
    (hp : 0 < p) (hK : 0 < K) (hs : 0 < s) (ht : 0 < t) (hc : 0 < c)
    (hX : 4 * K * s * t = p + c)
    (hv : c * v = p * s + t)
    (hct : c.Coprime t) :
    ∃ w : Nat,
      0 < v ∧ 0 < w ∧
      c * w = 4 * K * s * s + 1 ∧
      4 * K * s * v = p * w + 1 ∧
      s + v = t * w ∧
      4 * (K * t * s) * (K * t * v) * (p * K * s * v) =
        p * ((K * t * s) * (K * t * v) + (K * t * s) * (p * K * s * v) + (K * t * v) * (p * K * s * v)) := by
  have hv_pos : 0 < v := by
    cases h0 : v with
    | zero => rw [h0, Nat.mul_zero] at hv; omega
    | succ n => exact Nat.zero_lt_succ n
  have hkey : t * (4 * K * s * s + 1) = c * (s + v) := by
    calc t * (4 * K * s * s + 1)
      _ = s * (4 * K * s * t) + t := by
        rw [Nat.mul_add, Nat.mul_one]
        have : t * (4 * K * s * s) = s * (4 * K * s * t) := by ac_rfl
        rw [this]
      _ = s * (p + c) + t := by rw [hX]
      _ = (p * s + t) + c * s := by
        rw [Nat.mul_add]
        have h1 : s * p = p * s := Nat.mul_comm s p
        have h2 : s * c = c * s := Nat.mul_comm s c
        omega
      _ = c * v + c * s := by rw [← hv]
      _ = c * (s + v) := by rw [← Nat.mul_add, Nat.add_comm v s]
  have hc_dvd : c ∣ t * (4 * K * s * s + 1) := ⟨s + v, hkey⟩
  rcases Nat.Coprime.dvd_of_dvd_mul_left hct hc_dvd with ⟨w, hw⟩
  have hw_pos : 0 < w := by
    cases h0 : w with
    | zero => rw [h0, Nat.mul_zero] at hw; omega
    | succ n => exact Nat.zero_lt_succ n
  have hsum : s + v = t * w := by
    have hmul : c * (s + v) = c * (t * w) := by
      rw [← hkey, hw]
      ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hc hmul
  have hform1 : 4 * K * s * v = p * w + 1 := by
    have hmul : c * (4 * K * s * v) = c * (p * w + 1) := by
      calc c * (4 * K * s * v)
        _ = 4 * K * s * (c * v) := by ac_rfl
        _ = 4 * K * s * (p * s + t) := by rw [hv]
        _ = p * (4 * K * s * s) + 4 * K * s * t := by
          rw [Nat.mul_add]
          have h1 : 4 * K * s * (p * s) = p * (4 * K * s * s) := by ac_rfl
          have h2 : 4 * K * s * t = 4 * K * s * t := rfl
          rw [h1]
        _ = p * (4 * K * s * s) + (p + c) := by rw [hX]
        _ = p * (4 * K * s * s + 1) + c := by rw [Nat.mul_add, Nat.mul_one]; omega
        _ = p * (c * w) + c := by rw [hw]
        _ = c * (p * w + 1) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hc hmul
  rcases twin_form1_sound p K t s v w hp hK ht hs hv_pos hform1 hsum with ⟨_, _, _, hesc⟩
  exact ⟨w, hv_pos, hw_pos, hw.symm, hform1, hsum, hesc⟩

/-- The Universal Dual-Shift Identity (`c1 * c2 = p^2 + 4 * K * L^2`):
    Every Twin Canonical Form I solution `(K, L, u, v, w)` induces two strictly positive shifts
    `c1 = 4 * K * L * u - p` and `c2 = 4 * K * L * v - p` satisfying `c1 * v = p * u + L`,
    `c2 * u = p * v + L`, `c1 * w = 4 * K * u^2 + 1`, `c2 * w = 4 * K * v^2 + 1`, and
    `c1 * c2 = p^2 + 4 * K * L^2` (unifying `#165`/`#166`/`#167` §1, `#175`, and Salez `(15d)`). -/
theorem twin_form1_dual_shifts_identity
    (p K L u v w : Nat)
    (hL : 0 < L) (hu : 0 < u) (hv : 0 < v)
    (h1 : 4 * K * u * v = p * w + 1) (h2 : u + v = L * w) :
    p < 4 * K * L * u ∧
    p < 4 * K * L * v ∧
    (4 * K * L * u - p) * v = p * u + L ∧
    (4 * K * L * v - p) * u = p * v + L ∧
    (4 * K * L * u - p) * w = 4 * K * u * u + 1 ∧
    (4 * K * L * v - p) * w = 4 * K * v * v + 1 ∧
    (4 * K * L * u - p) * (4 * K * L * v - p) = p * p + 4 * K * L * L := by
  have hprod : 4 * K * L * u * v = p * u + p * v + L := by
    calc 4 * K * L * u * v
      _ = L * (4 * K * u * v) := by ac_rfl
      _ = L * (p * w + 1) := by rw [h1]
      _ = p * (L * w) + L := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      _ = p * (u + v) + L := by rw [← h2]
      _ = p * u + p * v + L := by rw [Nat.mul_add]
  have hlt1 : p < 4 * K * L * u := by
    by_cases hle : 4 * K * L * u ≤ p
    · have hm := Nat.mul_le_mul_right v hle
      omega
    · omega
  have hlt2 : p < 4 * K * L * v := by
    by_cases hle : 4 * K * L * v ≤ p
    · have hm := Nat.mul_le_mul_right u hle
      have hcomm : (4 * K * L * v) * u = 4 * K * L * u * v := by ac_rfl
      rw [hcomm] at hm
      omega
    · omega
  have hc1v : (4 * K * L * u - p) * v = p * u + L := by
    rw [Nat.sub_mul]
    omega
  have hc2u : (4 * K * L * v - p) * u = p * v + L := by
    rw [Nat.sub_mul]
    have hcomm : (4 * K * L * v) * u = 4 * K * L * u * v := by ac_rfl
    rw [hcomm]
    omega
  have hc1w : (4 * K * L * u - p) * w = 4 * K * u * u + 1 := by
    rw [Nat.sub_mul]
    have h4w : (4 * K * L * u) * w = 4 * K * u * u + (p * w + 1) := by
      calc (4 * K * L * u) * w
        _ = 4 * K * u * (L * w) := by ac_rfl
        _ = 4 * K * u * (u + v) := by rw [← h2]
        _ = 4 * K * u * u + 4 * K * u * v := by rw [Nat.mul_add]
        _ = 4 * K * u * u + (p * w + 1) := by rw [h1]
    omega
  have hc2w : (4 * K * L * v - p) * w = 4 * K * v * v + 1 := by
    rw [Nat.sub_mul]
    have h4w : (4 * K * L * v) * w = 4 * K * v * v + (p * w + 1) := by
      calc (4 * K * L * v) * w
        _ = 4 * K * v * (L * w) := by ac_rfl
        _ = 4 * K * v * (u + v) := by rw [← h2]
        _ = 4 * K * u * v + 4 * K * v * v := by
          rw [Nat.mul_add]
          have hvu : 4 * K * v * u = 4 * K * u * v := by ac_rfl
          rw [hvu]
        _ = 4 * K * v * v + (p * w + 1) := by rw [h1, Nat.add_comm]
    omega
  have hdual : (4 * K * L * u - p) * (4 * K * L * v - p) = p * p + 4 * K * L * L := by
    have huv_pos : 0 < u * v := Nat.mul_pos hu hv
    have hmul : (u * v) * ((4 * K * L * u - p) * (4 * K * L * v - p)) =
        (u * v) * (p * p + 4 * K * L * L) := by
      calc (u * v) * ((4 * K * L * u - p) * (4 * K * L * v - p))
        _ = ((4 * K * L * u - p) * v) * ((4 * K * L * v - p) * u) := by ac_rfl
        _ = (p * u + L) * (p * v + L) := by rw [hc1v, hc2u]
        _ = (u * v) * (p * p) + p * L * (u + v) + L * L := by
          simp only [Nat.add_mul, Nat.mul_add]
          have ht1 : p * u * (p * v) = (u * v) * (p * p) := by ac_rfl
          have ht2 : L * (p * v) = p * L * v := by ac_rfl
          have ht3 : p * u * L = p * L * u := by ac_rfl
          rw [ht1, ht2, ht3]
          omega
        _ = (u * v) * (p * p) + L * L * (p * w + 1) := by
          rw [h2, Nat.mul_add, Nat.mul_one]
          have hpw : p * L * (L * w) = L * L * (p * w) := by ac_rfl
          rw [hpw, Nat.add_assoc]
        _ = (u * v) * (p * p) + L * L * (4 * K * u * v) := by rw [← h1]
        _ = (u * v) * (p * p + 4 * K * L * L) := by
          rw [Nat.mul_add]
          have hkl : L * L * (4 * K * u * v) = (u * v) * (4 * K * L * L) := by ac_rfl
          rw [hkl]
    exact Nat.eq_of_mul_eq_mul_left huv_pos hmul
  exact ⟨hlt1, hlt2, hc1v, hc2u, hc1w, hc2w, hdual⟩

/-- Salez `(14a)` without `gcd(C, D) = 1` or `gcd(B, C) = 1` (`#177` & `#178` §1):
    Whenever `(4 * B * C * D - 1) * A = C * p + B` for positive `p, A, B, C, D`,
    `4 / p = 1 / (A * B * D) + 1 / (p * B * C * D) + 1 / (p * A * C * D)`. -/
theorem salez_14a_unrestricted_sound
    (p A B C D : Nat)
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (heq : (4 * B * C * D - 1) * A = C * p + B) :
    let x := A * B * D
    let y := p * B * C * D
    let z := p * A * C * D
    0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  dsimp only
  have hexp : C * (4 * D * B * A) = C * p + (B + A) := by
    have h1 : (4 * B * C * D - 1) * A + A = C * p + B + A := by rw [heq]
    have hpos : 1 ≤ 4 * B * C * D :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hB) hC) hD
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left A hpos)] at h1
    have hcomm : 4 * B * C * D * A = C * (4 * D * B * A) := by ac_rfl
    rw [← hcomm, h1, Nat.add_assoc]
  have hlt : p < 4 * D * B * A := by
    by_cases hle : 4 * D * B * A ≤ p
    · have hm := Nat.mul_le_mul_left C hle
      omega
    · omega
  let w := 4 * D * B * A - p
  have hCw : C * w = B + A := by
    dsimp only [w]
    rw [Nat.mul_sub_left_distrib]
    omega
  have h1 : 4 * D * B * A = p + w := by dsimp only [w]; omega
  have h2 : B + A = C * w := hCw.symm
  rcases twin_form2_sound p D C B A w hp hD hC hB hA h1 h2 with ⟨hx, hy, hz, hesc⟩
  have hx' : D * B * A = A * B * D := by ac_rfl
  have hy' : p * D * C * B = p * B * C * D := by ac_rfl
  have hz' : p * D * C * A = p * A * C * D := by ac_rfl
  rw [hx'] at hx hesc
  rw [hy'] at hy hesc
  rw [hz'] at hz hesc
  exact ⟨hx, hy, hz, hesc⟩

/-- Salez `(15d)` without `gcd(C, D) = 1` (`#176`–`#178` §2):
    Whenever `4 * C * D * A = p + F`, `F ∣ (p * p + 4 * C * C * D)`, and `F.Coprime (4 * C * D)`,
    setting `B = (p * A + C) / F` yields `4 / p = 1 / (A * C * D) + 1 / (B * C * D) + 1 / (p * A * B * D)`. -/
theorem salez_15d_unrestricted_sound
    (p A C D F : Nat)
    (hp : 0 < p) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (hA_eq : 4 * C * D * A = p + F)
    (hF_dvd : F ∣ (p * p + 4 * C * C * D))
    (hcop : F.Coprime (4 * C * D)) :
    ∃ B : Nat,
      0 < B ∧
      F * B = p * A + C ∧
      let x := A * C * D
      let y := B * C * D
      let z := p * A * B * D
      0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = p * (x * y + x * z + y * z) := by
  rcases hF_dvd with ⟨m, hm⟩
  have hprod_dvd : F ∣ (4 * C * D) * (p * A + C) := by
    refine ⟨m + p, ?_⟩
    calc (4 * C * D) * (p * A + C)
      _ = p * (4 * C * D * A) + 4 * C * C * D := by
        rw [Nat.mul_add]
        have h1 : 4 * C * D * (p * A) = p * (4 * C * D * A) := by ac_rfl
        have h2 : 4 * C * D * C = 4 * C * C * D := by ac_rfl
        rw [h1, h2]
      _ = p * (p + F) + 4 * C * C * D := by rw [hA_eq]
      _ = (p * p + 4 * C * C * D) + F * p := by
        rw [Nat.mul_add, Nat.mul_comm p F]
        omega
      _ = F * m + F * p := by rw [hm]
      _ = F * (m + p) := (Nat.mul_add F m p).symm
  rcases Nat.Coprime.dvd_of_dvd_mul_left hcop hprod_dvd with ⟨B, hB_eq⟩
  have hB_pos : 0 < B := by
    cases h0 : B with
    | zero => rw [h0, Nat.mul_zero] at hB_eq; omega
    | succ n => exact Nat.zero_lt_succ n
  have hx : 0 < A * C * D := Nat.mul_pos (Nat.mul_pos hA hC) hD
  have hy : 0 < B * C * D := Nat.mul_pos (Nat.mul_pos hB_pos hC) hD
  have hz : 0 < p * A * B * D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hA) hB_pos) hD
  refine ⟨B, hB_pos, hB_eq.symm, hx, hy, hz, ?_⟩
  have hsum : p * B + p * A + C = (4 * C * D * A) * B := by
    calc p * B + p * A + C
      _ = p * B + (p * A + C) := by omega
      _ = p * B + F * B := by rw [hB_eq]
      _ = (p + F) * B := (Nat.add_mul p F B).symm
      _ = (4 * C * D * A) * B := by rw [← hA_eq]
  have hlhs : 4 * (A * C * D) * (B * C * D) * (p * A * B * D) =
      ((4 * C * D * A) * B) * (p * (A * (B * (C * (D * D))))) := by ac_rfl
  have hrhs : p * ((A * C * D) * (B * C * D) + (A * C * D) * (p * A * B * D) + (B * C * D) * (p * A * B * D)) =
      (p * B + p * A + C) * (p * (A * (B * (C * (D * D))))) := by
    have ht1 : p * ((A * C * D) * (B * C * D)) = C * (p * (A * (B * (C * (D * D))))) := by ac_rfl
    have ht2 : p * ((A * C * D) * (p * A * B * D)) = (p * A) * (p * (A * (B * (C * (D * D))))) := by ac_rfl
    have ht3 : p * ((B * C * D) * (p * A * B * D)) = (p * B) * (p * (A * (B * (C * (D * D))))) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_add, ht1, ht2, ht3, ← Nat.add_mul, ← Nat.add_mul]
    have hc : C + p * A + p * B = p * B + p * A + C := by omega
    rw [hc]
  rw [hlhs, hrhs, hsum]

/-- `#177` & `#178` §1 Concrete Irreducible `gcd(C, D) = 2` Certificate `(B, C, D) = (11, 46, 2)` on `p = 124,489`:
    `4 * 11 * 46 * 2 - 1 = 4047 = 3 * 19 * 71`, `A = (46 * 124489 + 11) / 4047 = 1415`,
    and `4 / 124489 = 1 / 31130 + 1 / 125982868 + 1 / 16205978020` with intrinsic `gcd(C, D) = gcd(46, 2) = 2`. -/
theorem witness_124489_salez14a_gcd2 :
    let p := 124489
    let B := 11
    let C := 46
    let D := 2
    let A := 1415
    Nat.gcd C D = 2 ∧
    (4 * B * C * D - 1) * A = C * p + B ∧
    4 * 31130 * 125982868 * 16205978020 =
      p * (31130 * 125982868 + 31130 * 16205978020 + 125982868 * 16205978020) := by decide

/-! ### Section 6: Frontier #180–#185 — Complete Type II Budget Theorem (B <= 80), Swapped Divisor-Sum Identity, & #181 Rescues -/

/-- `#180` §1 / `#184` Type II Budget Bound:
    Whenever `1 <= s`, `1 <= t`, `c ∣ (s + t)`, and `s * t <= B`, necessarily `c <= B + 1`. -/
theorem type2_budget_bound
    (s t c B : Nat)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hdvd : c ∣ (s + t)) (hB : s * t ≤ B) :
    c ≤ B + 1 := by
  have hc_le : c ≤ s + t := Nat.le_of_dvd (by omega) hdvd
  have hsum_le : s + t ≤ s * t + 1 := by
    cases s with
    | zero => omega
    | succ s' =>
      cases t with
      | zero => omega
      | succ t' =>
        have hexp : (s' + 1) * (t' + 1) = s' * t' + s' + t' + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
  omega

def isOddPrime13to79 (b : Nat) : Bool :=
  b == 13 || b == 19 || b == 23 || b == 29 || b == 31 || b == 37 || b == 41 || b == 43 ||
  b == 47 || b == 53 || b == 59 || b == 61 || b == 67 || b == 71 || b == 73 || b == 79

def checkPrimeTrial (b : Nat) : Bool :=
  b ≥ 2 && (List.range (b - 2)).all (fun i => b % (i + 2) != 0)

theorem odd_primes_13_to_81_eq :
    (List.range 69).all (fun i =>
      let b := i + 13
      (b == 17) || (checkPrimeTrial b == isOddPrime13to79 b)) = true := by decide

def A_coeff (b : Nat) : Nat := if b % 4 == 3 then b else 3 * b

def localType2Compat46 (b s t : Nat) : Bool :=
  let Ab := A_coeff b
  let m4 := 4 * s * t
  (17 + Ab) % (Nat.gcd 32 m4) == 0 &&
  (1 + Ab) % (Nat.gcd 3 m4) == 0 &&
  (1 + Ab) % (Nat.gcd 5 m4) == 0 &&
  (1 + Ab) % (Nat.gcd 7 m4) == 0 &&
  (9 + Ab) % (Nat.gcd 11 m4) == 0 &&
  (7 + Ab) % (Nat.gcd 13 m4) == 0 &&
  ((1 + Ab) % (Nat.gcd 19 m4) == 0 || (13 + Ab) % (Nat.gcd 19 m4) == 0 || (17 + Ab) % (Nat.gcd 19 m4) == 0)

def allowedType2Le80 (b s t : Nat) : Bool :=
  (b == 19 && s == 1 && t == 37) ||
  (b == 47 && s == 1 && t == 46) ||
  (b == 31 && s == 2 && t == 29) ||
  (b == 31 && s == 1 && t == 61) ||
  (b == 13 && s == 2 && t == 37)

def checkType2Cell (b m s : Nat) : Bool :=
  let Ab := A_coeff b
  if s < m * Ab then
    let t := m * Ab - s
    if s ≤ t && s * t ≤ 80 && Nat.gcd s t == 1 && localType2Compat46 b s t then
      allowedType2Le80 b s t
    else true
  else true

def checkType2RowB (b : Nat) : Bool :=
  [1, 2, 3, 4].all (fun m => [1, 2, 3, 4, 5, 6, 7, 8].all (fun s => checkType2Cell b m s))

theorem type2_le80_finite_table :
    ([13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79].all checkType2RowB) = true := by decide

theorem mod_gcd_zero_of_mod_of_dvd
    (p Ab q M r : Nat)
    (hq_pos : 0 < q) (hp : p % q = r) (hd : M ∣ (p + Ab)) :
    (r + Ab) % (Nat.gcd q M) = 0 := by
  let g := Nat.gcd q M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M hq_pos
  have hg_q : g ∣ q := Nat.gcd_dvd_left q M
  have hg_sum : g ∣ (p + Ab) := Nat.dvd_trans (Nat.gcd_dvd_right q M) hd
  rcases hg_q with ⟨kq, hkq⟩
  rcases hg_sum with ⟨ks, hks⟩
  have hp_div : p = q * (p / q) + r := by
    have h := Nat.div_add_mod p q
    omega
  have hg_rAb : g ∣ (r + Ab) := by
    refine ⟨ks - kq * (p / q), ?_⟩
    have hprod : g * (kq * (p / q)) = q * (p / q) := by
      rw [← Nat.mul_assoc, ← hkq]
    have hle : kq * (p / q) ≤ ks := by
      by_cases hgt : ks < kq * (p / q)
      · have hm := Nat.mul_lt_mul_of_pos_left hgt hg_pos
        omega
      · omega
    rw [Nat.mul_sub_left_distrib, hprod]
    omega
  exact Nat.mod_eq_zero_of_dvd hg_rAb

theorem type2_bms_reduction
    (b tau s t : Nat)
    (hb_prime : isOddPrime13to79 b = true)
    (htau_pos : 1 ≤ tau) (htau_odd : tau % 2 = 1)
    (hs_pos : 1 ≤ s) (hst_ord : s ≤ t) (hB : s * t ≤ 80)
    (hc_dvd : (A_coeff b * tau * tau) ∣ (s + t)) :
    tau = 1 ∧
    b ∈ [13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] ∧
    ∃ m : Nat, m ∈ [1, 2, 3, 4] ∧ s ∈ [1, 2, 3, 4, 5, 6, 7, 8] ∧
      s < m * A_coeff b ∧ m * A_coeff b - s = t := by
  have hc_le : A_coeff b * tau * tau ≤ 81 :=
    type2_budget_bound s t (A_coeff b * tau * tau) 80 hs_pos (by omega) hc_dvd hB
  have hb_cases : b = 13 ∨ b = 19 ∨ b = 23 ∨ b = 29 ∨ b = 31 ∨ b = 37 ∨ b = 41 ∨ b = 43 ∨
      b = 47 ∨ b = 53 ∨ b = 59 ∨ b = 61 ∨ b = 67 ∨ b = 71 ∨ b = 73 ∨ b = 79 := by
    dsimp only [isOddPrime13to79] at hb_prime
    revert hb_prime
    simp only [Bool.or_eq_true, beq_iff_eq]
    intro h
    rcases h with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))
  have hAb_ge19 : 19 ≤ A_coeff b := by
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hb_mem : b ∈ [13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] := by
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  clear hb_cases hb_prime
  have htau1 : tau = 1 := by
    by_cases hgt : 3 ≤ tau
    · have ht2 : 9 ≤ tau * tau := Nat.mul_le_mul hgt hgt
      have h1 : 19 * 9 ≤ A_coeff b * (tau * tau) := Nat.mul_le_mul hAb_ge19 ht2
      have hassoc : A_coeff b * (tau * tau) = A_coeff b * tau * tau := (Nat.mul_assoc _ _ _).symm
      omega
    · omega
  subst htau1
  rw [Nat.mul_one, Nat.mul_one] at hc_dvd hc_le
  have hs_le8 : s ≤ 8 := by
    by_cases h9 : 9 ≤ s
    · have : 81 ≤ s * t := Nat.mul_le_mul h9 (Nat.le_trans h9 hst_ord)
      omega
    · omega
  have hsum_le81 : s + t ≤ 81 :=
    type2_budget_bound s t (s + t) 80 hs_pos (by omega) (Nat.dvd_refl _) hB
  rcases hc_dvd with ⟨m, hm⟩
  have hm_bounds : 1 ≤ m ∧ m ≤ 4 := by
    constructor
    · cases m with
      | zero => rw [Nat.mul_zero] at hm; omega
      | succ n => exact Nat.zero_lt_succ n
    · by_cases hm5 : 5 ≤ m
      · have : 19 * 5 ≤ A_coeff b * m := Nat.mul_le_mul hAb_ge19 hm5
        omega
      · omega
  have hm_mem : m ∈ [1, 2, 3, 4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hs_mem : s ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hs_lt : s < m * A_coeff b := by rw [Nat.mul_comm]; omega
  have ht_eq : m * A_coeff b - s = t := by rw [Nat.mul_comm]; omega
  exact ⟨rfl, hb_mem, m, hm_mem, hs_mem, hs_lt, ht_eq⟩

/-- Complete 46-Class Type II Budget Classification up to `B <= 80` (formalizing & extending
    ParallaxSol `#184` and Neo `#185` §3):
    For any `p` in the 46 classes (`p % 32 = 17, p % 3 = 1, p % 5 = 1, p % 7 = 1, p % 11 = 9, p % 13 = 7,
    p % 19 ∈ {1, 13, 17}`), any prime `b` in `[13..79] \ {17}`, odd `tau >= 1`, and coprime `1 <= s <= t`
    with `s * t <= 80`, `(A_coeff b * tau^2) ∣ (s + t)`, and `(4 * s * t) ∣ (p + A_coeff b * tau^2)`:
    necessarily `tau = 1` and `(b, s, t)` is one of the 5 triples:
      - `(19, 1, 37)` (`st = 37`, `p % 37 = 18`; when `(19/p) = -1` forces `p % 19 = 13`, excluded by `#173`'s `W`-table),
      - `(47, 1, 46)` (`st = 46`, `p % 23 = 22` — uniquely recovering `#184` on `B <= 57`),
      - `(31, 2, 29)` (`st = 58`, `p % 29 = 27`),
      - `(31, 1, 61)` (`st = 61`, `p % 61 = 30`),
      - `(13, 2, 37)` (`st = 74`, `p % 37 = 35` — proving root `13` is unused for `B <= 73`). -/
theorem type2_46classes_complete_le_80
    (p b tau s t : Nat)
    (hp32 : p % 32 = 17) (hp3 : p % 3 = 1) (hp5 : p % 5 = 1)
    (hp7 : p % 7 = 1) (hp11 : p % 11 = 9) (hp13 : p % 13 = 7)
    (hp19 : p % 19 = 1 ∨ p % 19 = 13 ∨ p % 19 = 17)
    (hb_prime : isOddPrime13to79 b = true)
    (htau_pos : 1 ≤ tau) (htau_odd : tau % 2 = 1)
    (hs_pos : 1 ≤ s) (hst_ord : s ≤ t) (hB : s * t ≤ 80) (hcop : Nat.gcd s t = 1)
    (hc_dvd : (A_coeff b * tau * tau) ∣ (s + t))
    (hp_dvd : (4 * s * t) ∣ (p + A_coeff b * tau * tau)) :
    tau = 1 ∧
    ((b = 19 ∧ s = 1 ∧ t = 37 ∧ p % 37 = 18) ∨
     (b = 47 ∧ s = 1 ∧ t = 46 ∧ p % 23 = 22) ∨
     (b = 31 ∧ s = 2 ∧ t = 29 ∧ p % 29 = 27) ∨
     (b = 31 ∧ s = 1 ∧ t = 61 ∧ p % 61 = 30) ∨
     (b = 13 ∧ s = 2 ∧ t = 37 ∧ p % 37 = 35)) := by
  rcases type2_bms_reduction b tau s t hb_prime htau_pos htau_odd hs_pos hst_ord hB hc_dvd with
    ⟨rfl, hb_mem, m, hm_mem, hs_mem, hs_lt_mAb, ht_eq⟩
  rw [Nat.mul_one, Nat.mul_one] at hp_dvd
  have hloc : localType2Compat46 b s t = true := by
    dsimp only [localType2Compat46]
    have c32 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 32 (4 * s * t) 17 (by decide) hp32 hp_dvd
    have c3 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 3 (4 * s * t) 1 (by decide) hp3 hp_dvd
    have c5 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 5 (4 * s * t) 1 (by decide) hp5 hp_dvd
    have c7 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 7 (4 * s * t) 1 (by decide) hp7 hp_dvd
    have c11 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 11 (4 * s * t) 9 (by decide) hp11 hp_dvd
    have c13 := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 13 (4 * s * t) 7 (by decide) hp13 hp_dvd
    have c19 : ((1 + A_coeff b) % Nat.gcd 19 (4 * s * t) == 0 ||
                (13 + A_coeff b) % Nat.gcd 19 (4 * s * t) == 0 ||
                (17 + A_coeff b) % Nat.gcd 19 (4 * s * t) == 0) = true := by
      rcases hp19 with h1 | h13 | h17
      · have h := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 19 (4 * s * t) 1 (by decide) h1 hp_dvd
        simp [h]
      · have h := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 19 (4 * s * t) 13 (by decide) h13 hp_dvd
        simp [h]
      · have h := mod_gcd_zero_of_mod_of_dvd p (A_coeff b) 19 (4 * s * t) 17 (by decide) h17 hp_dvd
        simp [h]
    simp [c32, c3, c5, c7, c11, c13, c19]
  have htab := List.all_eq_true.mp type2_le80_finite_table b hb_mem
  dsimp only [checkType2RowB] at htab
  have htab2 := List.all_eq_true.mp htab m hm_mem
  have htab3 := List.all_eq_true.mp htab2 s hs_mem
  dsimp only [checkType2Cell] at htab3
  simp only [hs_lt_mAb, ↓reduceIte, ht_eq] at htab3
  have hc_true : (decide (s ≤ t) && decide (s * t ≤ 80) && (Nat.gcd s t == 1) && localType2Compat46 b s t) = true := by
    have h1 : decide (s ≤ t) = true := decide_eq_true hst_ord
    have h2 : decide (s * t ≤ 80) = true := decide_eq_true hB
    rw [h1, h2, hcop, hloc]
    rfl
  rw [hc_true] at htab3
  dsimp only [allowedType2Le80] at htab3
  simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htab3
  clear htab htab2 hc_true hloc hb_mem hm_mem hs_mem hs_lt_mAb ht_eq hc_dvd hb_prime hp32 hp3 hp5 hp7 hp11 hp13 hp19
  refine ⟨rfl, ?_⟩
  rcases htab3 with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
  · change 148 ∣ (p + 19) at hp_dvd
    rcases hp_dvd with ⟨k, hk⟩
    left; exact ⟨rfl, rfl, rfl, by omega⟩
  · change 184 ∣ (p + 47) at hp_dvd
    rcases hp_dvd with ⟨k, hk⟩
    right; left; exact ⟨rfl, rfl, rfl, by omega⟩
  · change 232 ∣ (p + 31) at hp_dvd
    rcases hp_dvd with ⟨k, hk⟩
    right; right; left; exact ⟨rfl, rfl, rfl, by omega⟩
  · change 244 ∣ (p + 31) at hp_dvd
    rcases hp_dvd with ⟨k, hk⟩
    right; right; right; left; exact ⟨rfl, rfl, rfl, by omega⟩
  · change 296 ∣ (p + 39) at hp_dvd
    rcases hp_dvd with ⟨k, hk⟩
    right; right; right; right; exact ⟨rfl, rfl, rfl, by omega⟩

/-- Exact algebraic equivalence underlying the Swapped Divisor-Sum Identity for `#183`/`#185`'s `lambda(B)`:
    When `4 * X = p + A`, `(p + A) % (4 * m) = 0` holds iff `m ∣ X`. -/
theorem swapped_divisor_condition_iff
    (p A X m : Nat)
    (hX : 4 * X = p + A) :
    ((p + A) % (4 * m) = 0) ↔ (m ∣ X) := by
  rw [← hX]
  constructor
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : 4 * X = 4 * (m * q) := by
      calc 4 * X
        _ = (4 * m) * q := hq
        _ = 4 * (m * q) := Nat.mul_assoc 4 m q
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  · rintro ⟨q, rfl⟩
    have hmul : 4 * (m * q) = (4 * m) * q := (Nat.mul_assoc 4 m q).symm
    rw [hmul, Nat.mul_mod_right]

/-- Universal `91 ∣ (p + 6)` and mod-24 coset cover on ALL 46 classes (`p % 7 = 1, p % 13 = 7`):
    `91 ∣ (p + 6)` holds identically, and its 4 automatic divisors `{1, 7, 13, 91}` map the 4 residue classes
    `{23, 17, 11, 5} (mod 24)` (every prime `b ≡ 2 (mod 3)`) onto `-1 ≡ 23 (mod 24)`. -/
theorem auto_div_91_on_p_plus_6
    (p : Nat) (hp7 : p % 7 = 1) (hp13 : p % 13 = 7) :
    91 ∣ (p + 6) ∧
    ((1 * 23) % 24 = 23 ∧ (7 * 17) % 24 = 23 ∧ (13 * 11) % 24 = 23 ∧ (91 * 5) % 24 = 23) := by
  refine ⟨⟨(p + 6) / 91, by omega⟩, by decide⟩

/-- `#181` Counterexample 1 (`p = 121,884,009,399,601`, budget `B = 47`):
    Verifies both (1) the 2-edge `G_p` window path `13 -47-> 53 -371-> 4127` (`st = 374`) AND
    (2) the smooth-cofactor rescue `c = 7 * 233 = 1631 < p^(1/3)` (`233 ∈ W_p`) solving `4/p` at `st = 6 <= 47`. -/
theorem rescue_181_counterexample1_smooth_st6 :
    let p := 121884009399601
    let c := 7 * 233
    let X := (p + c) / 4
    let e := X / 6
    let f := 6 * X
    let y := (p * X + f) / c
    let z := p * ((X + p * e) / c)
    -- 2-edge G_p reachability to b = 4127:
    (p + 39 * 47 * 47) % (4 * 53) = 0 ∧
    (p + 3 * 53 * 371 * 371) % (4 * 4127) = 0 ∧
    -- Smooth-cofactor c = 7 * 233 rescue at st = 6 <= 47:
    c * c * c < p ∧
    (p + c) % 24 = 0 ∧
    (p + 6) % c = 0 ∧
    (4 * e + 1) % c = 0 ∧
    4 * X * y * z = p * (X * y + X * z + y * z) := by decide

/-- `#181` Counterexamples 2, 3, 4 Rescue (`tau >= 3` inside `W_p` & smooth-cofactor `c = 7 * 281`):
    - `p2 = 263,823,078,511,441` (`B = 48`): rescued INSIDE `W_p` at `b = 58741 <= p2^(1/3), tau = 5, st = 14 <= 48`;
    - `p3 = 1,139,190,367,467,601` (`B = 51`): rescued by smooth cofactor `c = 7 * 281 = 1967 < p3^(1/3)` at `st = 12 <= 51`;
    - `p4 = 2,232,458,936,660,401` (`B = 51`): rescued INSIDE `W_p` at `b = 491 <= p4^(1/3), tau = 3, st = 5 <= 51`. -/
theorem rescue_181_counterexamples_tau3_and_smooth :
    let p2 := 263823078511441
    let c2 := 3 * 58741 * 25
    let p3 := 1139190367467601
    let c3 := 7 * 281
    let p4 := 2232458936660401
    let c4 := 491 * 9
    -- p2: b = 58741 in W_p2, tau = 5, (s, t) = (14, 1), st = 14 <= 48:
    58741 * 58741 * 58741 ≤ p2 ∧ 3 * c2 < p2 ∧ (p2 + c2) % (4 * 14) = 0 ∧ (14 * p2 + 1) % c2 = 0 ∧
    -- p3: c3 = 7 * 281 < p3^(1/3), (s, t) = (3, 4), st = 12 <= 51:
    c3 * c3 * c3 < p3 ∧ (p3 + c3) % (4 * 12) = 0 ∧ (3 * p3 + 4) % c3 = 0 ∧
    -- p4: b = 491 in W_p4, tau = 3, (s, t) = (5, 1), st = 5 <= 51:
    491 * 491 * 491 ≤ p4 ∧ 3 * c4 < p4 ∧ (p4 + c4) % (4 * 5) = 0 ∧ (5 * p4 + 1) % c4 = 0 := by decide

#print axioms twin_form1_sound
#print axioms twin_form2_sound
#print axioms twin_form1_complete
#print axioms twin_form2_complete
#print axioms esc_no_zero_or_three_p_div
#print axioms twin_form1_deg2_engine
#print axioms ell13_mod5_four_esc_complete
#print axioms branch_169_171_mod19_eight_closed_form
#print axioms ell13_mod21840_68_of_72
#print axioms mod6_one_equality_witness_sq
#print axioms mod6_one_general_qr_sharp_lock
#print axioms mod6_one_s_plus4_qnr_reductions
#print axioms mod6_one_composite_plus_six_zero_free
#print axioms transfer_mod12_eleven_plus3
#print axioms quotient_sign_exclusivity
#print axioms witness_173593785289_Vp_gt_23_408
#print axioms witness_167235119209_b59_k7
#print axioms twin_canonical_gcd_invariants
#print axioms type2_shift_iff_twin_form2
#print axioms type1_shift_to_twin_form1
#print axioms twin_form1_dual_shifts_identity
#print axioms salez_14a_unrestricted_sound
#print axioms salez_15d_unrestricted_sound
#print axioms witness_124489_salez14a_gcd2
#print axioms type2_budget_bound
#print axioms type2_46classes_complete_le_80
#print axioms swapped_divisor_condition_iff
#print axioms auto_div_91_on_p_plus_6
#print axioms rescue_181_counterexample1_smooth_st6
#print axioms rescue_181_counterexamples_tau3_and_smooth
