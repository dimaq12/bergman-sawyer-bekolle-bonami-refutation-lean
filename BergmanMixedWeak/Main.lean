import BergmanMixedWeak.LowerBound

/-! # The main results -/

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate

namespace BergmanMixedWeak

/-- There are weights `u = v`, bounded above and below, with characteristics at most `11/3`, for which
the best constant in the mixed estimate is at least `n / (6π)`, both for `P⁺` and for `P`. -/
theorem uniform_estimate_fails (n : ℕ) :
    ∃ σ : ℂ → ℝ, Measurable σ ∧ (∃ M, ∀ z, 1 ≤ σ z ∧ σ z ≤ M) ∧ IsWeight σ ∧
      charB1 σ ≤ ENNReal.ofReal (11 / 3) ∧ charBinf σ ≤ ENNReal.ofReal (11 / 3) ∧
      ∃ f : ℂ → ℂ, MemL1 f (fun z => σ z * σ z) ∧ normL1 f (fun z => σ z * σ z) = 1 ∧
        ENNReal.ofReal (n / (6 * Real.pi)) ≤ normWeak (mixedPos σ f) (fun z => σ z * σ z) ∧
        ENNReal.ofReal (n / (6 * Real.pi)) ≤ normWeak (mixedProj σ f) (fun z => σ z * σ z) := by
  have hpi := Real.pi_pos
  set a : ℕ → ℝ := fun _ => 0
  set S : Set ℕ := {k | 5 ≤ k ∧ k < n + 5}
  have hS : ∀ k ∈ S, 5 ≤ k := fun k hk => hk.1
  have hN : n + 5 ∈ S → (0 : ℝ) ≤ a (n + 5) := fun h => absurd h.2 (lt_irrefl _)
  have hF : ∀ k ∈ Finset.Ico 5 (n + 5), k ∈ S := fun k hk => Finset.mem_Ico.1 hk
  have hfin : S.Finite := (finite_lt_nat (n + 5)).subset fun k hk => hk.2
  have hcard : (6 : ℝ) * ((Finset.Ico 5 (n + 5)).card / (36 * Real.pi)) = n / (6 * Real.pi) := by
    rw [Nat.card_Ico, Nat.add_sub_cancel]; field_simp; ring
  refine ⟨spikeWeight a S, measurable_spikeWeight a S, ⟨max 1 (height (n + 5)), fun z =>
    ⟨one_le_spikeWeight a S z, ?_⟩⟩, isWeight_spikeWeight hS fun R => hfin.subset fun k hk => hk.1,
    charB1_spikeWeight_le a S, charBinf_spikeWeight_le a S, testFun 0 (n + 5), memL1_testFun hN,
    normL1_testFun hN, ?_, ?_⟩
  · by_cases h : ∃ k ∈ S, z ∈ spike (a k) k
    · obtain ⟨k, hk, hz⟩ := h
      rw [spikeWeight_of_mem hS hk hz]
      refine le_max_of_le_right ?_
      unfold height
      gcongr
      · norm_num
      · exact hk.2.le
    · push Not at h
      rw [spikeWeight_of_notMem h]; exact le_max_left _ _
  · rw [← hcard]
    refine normWeak_ge hS hF (by norm_num) fun k hk z hz => ?_
    have := mixedPos_gt hS (f := testFun 0 (n + 5)) (c := 0) (s := 1) one_pos (N := n + 5)
      (ae_of_all _ fun w => by rw [enorm_testFun]; simp) (hF k hk) (hF k hk).2 rfl hz
    simpa using this
  · rw [← hcard]
    exact normWeak_ge hS hF (by norm_num) fun k hk z hz =>
      mixedProj_gt hS hN (hF k hk) (hF k hk).2 rfl hz

/-- No function `φ` of the characteristics which is finite at `(11/3, 11/3)` and monotone gives an
admissible constant for `P⁺`, or for `P`, even if only bounded weights are considered. -/
theorem no_monotone_constant (φ : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞)
    (hφ : ∀ s s' t t', s ≤ s' → t ≤ t' → φ s t ≤ φ s' t')
    (hfin : φ (ENNReal.ofReal (11 / 3)) (ENNReal.ofReal (11 / 3)) < ∞) :
    (∃ σ : ℂ → ℝ, IsWeight σ ∧ (∃ M, ∀ z, 1 ≤ σ z ∧ σ z ≤ M) ∧
      ¬ MixedBoundPos σ σ (φ (charB1 σ) (charBinf σ))) ∧
    ∃ σ : ℂ → ℝ, IsWeight σ ∧ (∃ M, ∀ z, 1 ≤ σ z ∧ σ z ≤ M) ∧
      ¬ MixedBoundProj σ σ (φ (charB1 σ) (charBinf σ)) := by
  have hpi := Real.pi_pos
  set A := (φ (ENNReal.ofReal (11 / 3)) (ENNReal.ofReal (11 / 3))).toReal with hA
  obtain ⟨n, hn⟩ := exists_nat_gt (A * (6 * Real.pi))
  obtain ⟨σ, -, hb, hw, h1, h2, f, hf, hf1, hP, hQ⟩ := uniform_estimate_fails n
  have hlt : φ (charB1 σ) (charBinf σ) < ENNReal.ofReal (n / (6 * Real.pi)) := by
    refine (hφ _ _ _ _ h1 h2).trans_lt ?_
    rw [← ENNReal.ofReal_toReal hfin.ne, ← hA, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      ENNReal.toReal_nonneg, lt_div_iff₀ (by positivity)]
    exact hn
  refine ⟨⟨σ, hw, hb, fun h => ?_⟩, ⟨σ, hw, hb, fun h => ?_⟩⟩
  · have := h f hf
    rw [hf1, mul_one] at this
    exact absurd (hP.trans this) (not_le.2 hlt)
  · have := h f hf
    rw [hf1, mul_one] at this
    exact absurd (hQ.trans this) (not_le.2 hlt)

/-- The horizontal position of the rectangle of level `k`: the levels in `[4^m, 4^(m+1))` form a tower
above the point `m`. -/
noncomputable def position (k : ℕ) : ℝ := (Nat.log 4 k : ℝ)

/-- The single weight of the second theorem. -/
noncomputable def towerWeight : ℂ → ℝ := spikeWeight position {k | 5 ≤ k}

theorem position_of_mem {m k : ℕ} (hk : k ∈ Finset.Ico (4 ^ m) (4 ^ (m + 1))) : position k = m := by
  rw [Finset.mem_Ico] at hk
  rw [position, Nat.log_eq_of_pow_le_of_lt_pow hk.1 hk.2]

theorem position_finite (R : ℝ) : {k : ℕ | k ∈ {k : ℕ | 5 ≤ k} ∧ |position k| ≤ R}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine (finite_lt_nat (4 ^ (n + 1))).subset fun k hk => ?_
  have h1 : (Nat.log 4 k : ℝ) ≤ n := ((le_abs_self _).trans hk.2).trans hn
  have h2 : Nat.log 4 k ≤ n := by exact_mod_cast h1
  exact (Nat.lt_pow_succ_log_self (by norm_num) k).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem five_le_of_mem {m k : ℕ} (hm : 2 ≤ m) (hk : k ∈ Finset.Ico (4 ^ m) (4 ^ (m + 1))) : 5 ≤ k := by
  have h1 := (Finset.mem_Ico.1 hk).1
  have h2 : 4 ^ 2 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

theorem position_box (m : ℕ) : (m : ℝ) ≤ position (4 ^ (m + 1)) := by
  rw [position, Nat.log_pow (by norm_num)]; push_cast; linarith

theorem card_tower (m : ℕ) : ((Finset.Ico (4 ^ m) (4 ^ (m + 1))).card : ℝ) = 3 * 4 ^ m := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast; ring

/-- The function `∑ 2^{-m} |H_m|⁻¹ 1_{H_m}` with one test rectangle below each tower. -/
noncomputable def towerSum (w : ℂ) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) * bump m (4 ^ (m + 1)) w

/-- The function `towerSum` with values in `ℂ`. -/
noncomputable def towerFun (w : ℂ) : ℂ := ((towerSum w).toReal : ℂ)

theorem measurable_towerSum : Measurable towerSum :=
  Measurable.tsum fun _ => (measurable_bump _ _).const_mul _

theorem sum_half : ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geometric_two,
    tsum_geometric_two]
  simp

theorem enorm_towerFun_le (w : ℂ) : ‖towerFun w‖ₑ ≤ towerSum w := by
  rw [towerFun, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem enorm_towerFun_ae : ∀ᵐ w ∂(volume.restrict upperHalf), ‖towerFun w‖ₑ = towerSum w := by
  have h : ∫⁻ w in upperHalf, towerSum w ≠ ∞ := by
    unfold towerSum
    rw [lintegral_tsum fun m => ((measurable_bump _ _).const_mul _).aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_bump _ _), lintegral_bump, mul_one]
    rw [sum_half]; exact ENNReal.ofNat_ne_top
  filter_upwards [ae_lt_top measurable_towerSum h] with w hw
  rw [towerFun, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hw.ne]

theorem normL1_towerFun_le : normL1 towerFun (fun z => towerWeight z * towerWeight z) ≤ 2 := by
  have hm : Measurable fun z => ENNReal.ofReal (towerWeight z * towerWeight z) :=
    ((measurable_spikeWeight _ _).mul (measurable_spikeWeight _ _)).ennreal_ofReal
  have hmb : ∀ m : ℕ, Measurable fun z =>
      ENNReal.ofReal (towerWeight z * towerWeight z) * bump m (4 ^ (m + 1)) z :=
    fun m => hm.mul (measurable_bump _ _)
  have hma : ∀ m : ℕ, AEMeasurable (fun z => ENNReal.ofReal ((1 / 2) ^ m) *
      (ENNReal.ofReal (towerWeight z * towerWeight z) * bump m (4 ^ (m + 1)) z))
      (volume.restrict upperHalf) := fun m => ((hmb m).const_mul _).aemeasurable
  rw [normL1_eq (σ := fun z => towerWeight z * towerWeight z) ((measurable_spikeWeight _ _).mul (measurable_spikeWeight _ _))]
  calc _ ≤ ∫⁻ z in upperHalf, ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) *
        (ENNReal.ofReal (towerWeight z * towerWeight z) * bump m (4 ^ (m + 1)) z) := by
        refine lintegral_mono fun z => ?_
        refine (mul_le_mul' le_rfl (enorm_towerFun_le z)).trans (le_of_eq ?_)
        rw [towerSum, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun m => by ring
    _ = ∑' m : ℕ, ENNReal.ofReal ((1 / 2) ^ m) := by
        rw [lintegral_tsum hma]
        refine tsum_congr fun m => ?_
        rw [lintegral_const_mul _ (hmb m)]
        have := lintegral_bump_weighted (a := position) (S := {k | 5 ≤ k}) (c := m)
          (N := 4 ^ (m + 1)) fun _ => position_box m
        unfold towerWeight
        rw [this, mul_one]
    _ ≤ 2 := sum_half.le

theorem memL1_towerFun : MemL1 towerFun (fun z => towerWeight z * towerWeight z) :=
  ⟨(Complex.measurable_ofReal.comp measurable_towerSum.ennreal_toReal).aestronglyMeasurable,
    normL1_towerFun_le.trans_lt ENNReal.ofNat_lt_top⟩

/-- A quantity which dominates `2^m/(2π)` for all `m ≥ 2` is infinite. -/
theorem eq_top_of_pow_le {x : ℝ≥0∞} (h : ∀ m : ℕ, 2 ≤ m → ENNReal.ofReal (2 ^ m / (2 * Real.pi)) ≤ x) :
    x = ∞ := by
  have hpi := Real.pi_pos
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r * (2 * Real.pi)) (one_lt_two (α := ℝ))
  refine le_trans ?_ (h (n + 2) (by omega))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity)]
  exact hn.le.trans (pow_le_pow_right₀ one_le_two (by omega))

/-- For the function `towerFun`, which belongs to `L¹(ℍ, uv)`, the function `v⁻¹ P⁺(f v)` does not
belong to `L^{1,∞}(ℍ, uv)`. -/
theorem normWeak_towerFun :
    normWeak (mixedPos towerWeight towerFun) (fun z => towerWeight z * towerWeight z) = ∞ := by
  have hpi := Real.pi_pos
  refine eq_top_of_pow_le fun m hm => ?_
  have hS : ∀ k ∈ {k : ℕ | 5 ≤ k}, 5 ≤ k := fun k hk => hk
  have hs : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have h := normWeak_ge (a := position) hS (F := Finset.Ico (4 ^ m) (4 ^ (m + 1)))
    (fun k hk => five_le_of_mem hm hk) (t := 6 * (1 / 2) ^ m) (by positivity)
    (G := mixedPos towerWeight towerFun) fun k hk z hz =>
      mixedPos_gt hS hs (c := m) (N := 4 ^ (m + 1)) (by
        filter_upwards [enorm_towerFun_ae] with w hw
        rw [hw]
        exact le_tsum (f := fun m : ℕ => ENNReal.ofReal ((1 / 2) ^ m) *
          bump m (4 ^ (m + 1)) w) m) (five_le_of_mem hm hk)
        (Finset.mem_Ico.1 hk).2 (position_of_mem hk) hz
  refine le_trans (le_of_eq ?_) h
  rw [card_tower]
  congr 1
  have e : (2 : ℝ) ^ m = (1 / 2) ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
  rw [e]; field_simp; norm_num

theorem normWeak_tower_proj {m : ℕ} (hm : 2 ≤ m) :
    ENNReal.ofReal (4 ^ m / (2 * Real.pi)) ≤
      normWeak (mixedProj towerWeight (testFun m (4 ^ (m + 1))))
        (fun z => towerWeight z * towerWeight z) := by
  have hpi := Real.pi_pos
  have hS : ∀ k ∈ {k : ℕ | 5 ≤ k}, 5 ≤ k := fun k hk => hk
  have h := normWeak_ge (a := position) hS (F := Finset.Ico (4 ^ m) (4 ^ (m + 1)))
    (fun k hk => five_le_of_mem hm hk) (t := 6) (by norm_num)
    (G := mixedProj towerWeight (testFun m (4 ^ (m + 1)))) fun k hk z hz =>
      mixedProj_gt hS (c := m) (N := 4 ^ (m + 1)) (fun _ => position_box m) (five_le_of_mem hm hk)
        (Finset.mem_Ico.1 hk).2 (position_of_mem hk) hz
  refine le_trans (le_of_eq ?_) h
  rw [card_tower]
  congr 1
  field_simp; norm_num

/-- For the single pair `u = v = towerWeight` no finite constant is admissible for `P⁺`. -/
theorem tower_no_bound_pos {C : ℝ≥0∞} (hC : C < ∞) : ¬ MixedBoundPos towerWeight towerWeight C := by
  intro h
  have h1 := h towerFun memL1_towerFun
  rw [normWeak_towerFun, top_le_iff] at h1
  exact (ENNReal.mul_lt_top hC memL1_towerFun.2).ne h1

/-- For the single pair `u = v = towerWeight` no finite constant is admissible for `P`. -/
theorem tower_no_bound_proj {C : ℝ≥0∞} (hC : C < ∞) : ¬ MixedBoundProj towerWeight towerWeight C := by
  intro h
  refine hC.ne (eq_top_of_pow_le fun m hm => ?_)
  have hbox : 4 ^ (m + 1) ∈ {k : ℕ | 5 ≤ k} → (m : ℝ) ≤ position (4 ^ (m + 1)) :=
    fun _ => position_box m
  have h1 := h (testFun m (4 ^ (m + 1))) (memL1_testFun hbox)
  have h2 : normL1 (testFun m (4 ^ (m + 1))) (fun z => towerWeight z * towerWeight z) = 1 :=
    normL1_testFun hbox
  rw [h2, mul_one] at h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((normWeak_tower_proj hm).trans h1)
  have hpi := Real.pi_pos
  gcongr
  norm_num

/-- One pair of weights `u = v`, bounded on every tent and with characteristics at most `11/3`, for
which `f ↦ v⁻¹ P⁺(f v)` does not map `L¹(ℍ, uv)` into `L^{1,∞}(ℍ, uv)`, and for which the mixed estimate
for `P` fails with every finite constant. -/
theorem single_pair_fails :
    ∃ σ : ℂ → ℝ, Measurable σ ∧ (∀ z, 1 ≤ σ z) ∧
      (∀ I, IsInterval I → ∃ M, ∀ z ∈ tent I, σ z ≤ M) ∧
      IsWeight σ ∧ IsWeight (fun z => σ z * σ z) ∧
      charB1 σ ≤ ENNReal.ofReal (11 / 3) ∧ charBinf σ ≤ ENNReal.ofReal (11 / 3) ∧
      (∃ f, MemL1 f (fun z => σ z * σ z) ∧ normWeak (mixedPos σ f) (fun z => σ z * σ z) = ∞) ∧
      (∀ C < ∞, ¬ MixedBoundPos σ σ C) ∧ ∀ C < ∞, ¬ MixedBoundProj σ σ C := by
  have hS : ∀ k ∈ {k : ℕ | 5 ≤ k}, 5 ≤ k := fun k hk => hk
  refine ⟨towerWeight, measurable_spikeWeight _ _, one_le_spikeWeight _ _, fun I hI => ?_,
    isWeight_spikeWeight hS position_finite, isWeight_spikeWeight_sq hS position_finite,
    charB1_spikeWeight_le _ _, charBinf_spikeWeight_le _ _,
    ⟨towerFun, memL1_towerFun, normWeak_towerFun⟩, fun C hC => tower_no_bound_pos hC,
    fun C hC => tower_no_bound_proj hC⟩
  obtain ⟨M, -, hM⟩ := spikeWeight_bounded hS position_finite hI
  exact ⟨M, hM⟩

/-- The mixed weak-type statement for `u ∈ B₁` and `v ∈ B_∞` is false. -/
theorem not_mixedWeakTypeStatement : ¬ MixedWeakTypeStatement := by
  intro h
  obtain ⟨σ, -, -, -, hw, -, h1, h2, -, h3, -⟩ := single_pair_fails
  obtain ⟨C, hC, hb⟩ := h σ σ hw hw (h1.trans_lt ENNReal.ofReal_lt_top)
    (h2.trans_lt ENNReal.ofReal_lt_top)
  exact h3 C hC hb

/-- Neither the weight nor its square has bounded hyperbolic oscillation. -/
theorem tower_not_bho : ¬ BoundedHyperbolicOscillation towerWeight ∧
    ¬ BoundedHyperbolicOscillation (fun z => towerWeight z * towerWeight z) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have key : ∀ k : ℕ, 5 ≤ k → ∃ I, IsInterval I ∧ ∃ z ∈ topHalf I, ∃ w ∈ topHalf I,
      towerWeight z = height k ∧ towerWeight w = 1 := by
    intro k hk
    have hq : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hlt : position k < position k + (1 / 2) ^ k := by linarith
    have hl : len (Ico (position k) (position k + (1 / 2) ^ k)) = (1 / 2) ^ k := by
      rw [len_Ico hlt]; ring
    have h8 : 18 * Real.pi * (1 / 8) ^ k < (1 / 2) ^ k / 2 := by
      have e : ((1 : ℝ) / 8) ^ k = (1 / 2) ^ k * (1 / 4) ^ k := by rw [← mul_pow]; norm_num
      have e2 : ((1 : ℝ) / 4) ^ k ≤ (1 / 4) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      norm_num at e2
      have e3 : 18 * Real.pi * (1 / 4) ^ k < 1 / 2 := by
        have : (0 : ℝ) < (1 / 4) ^ k := by positivity
        nlinarith
      rw [e]; nlinarith
    refine ⟨_, isInterval_Ico hlt, ⟨position k, (1 / 2) ^ k⟩, ⟨⟨le_rfl, hlt⟩, ?_⟩,
      ⟨position k + (1 / 2) ^ k / 2, (1 / 2) ^ k⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [hl]; exact ⟨half_lt_self hq, le_rfl⟩
    · change position k ≤ position k + (1 / 2) ^ k / 2; linarith
    · change position k + (1 / 2) ^ k / 2 < position k + (1 / 2) ^ k; linarith
    · rw [hl]; exact ⟨half_lt_self hq, le_rfl⟩
    · refine spikeWeight_of_mem (fun k hk => hk) hk ⟨⟨le_rfl, ?_⟩, ⟨half_lt_self hq, le_rfl⟩⟩
      change position k ≤ position k + _
      have : (0 : ℝ) < 18 * Real.pi * (1 / 8) ^ k := by positivity
      linarith
    · refine spikeWeight_of_notMem fun j _ hj => ?_
      have hjk : j = k := level_unique hj.2 ⟨half_lt_self hq, le_rfl⟩
      subst hjk
      have h2 : position j + (1 / 2) ^ j / 2 ≤ position j + 18 * Real.pi * (1 / 8) ^ j := hj.1.2
      linarith
  have big : ∀ c : ℝ, ∃ k : ℕ, 5 ≤ k ∧ c < height k := by
    intro c
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c * (18 * Real.pi)) (by norm_num : (1 : ℝ) < 4)
    refine ⟨n + 5, by omega, ?_⟩
    rw [height, lt_div_iff₀ (by positivity)]
    exact hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  constructor
  · rintro ⟨c, -, hc⟩
    obtain ⟨k, hk, hck⟩ := big c
    obtain ⟨I, hI, z, hz, w, hw, e1, e2⟩ := key k hk
    have := hc I hI z hz w hw
    rw [e1, e2] at this; linarith
  · rintro ⟨c, -, hc⟩
    obtain ⟨k, hk, hck⟩ := big c
    obtain ⟨I, hI, z, hz, w, hw, e1, e2⟩ := key k hk
    have := hc I hI z hz w hw
    simp only [e1, e2] at this
    have h1 := one_le_height hk
    nlinarith

/-- The integral of `uv` over the unit tent at `m` is at least `4^m/(12π)`, whereas that of `u = v` is
at most `11/3`. -/
theorem tower_tent_integrals {m : ℕ} (hm : 2 ≤ m) :
    ENNReal.ofReal (4 ^ m / (12 * Real.pi)) ≤
        ∫⁻ z in tent (Ico (m : ℝ) (m + 1)), ENNReal.ofReal (towerWeight z * towerWeight z) ∧
      ∫⁻ z in tent (Ico (m : ℝ) (m + 1)), ENNReal.ofReal (towerWeight z) ≤
        ENNReal.ofReal (11 / 3) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hlt : (m : ℝ) < m + 1 := by linarith
  have hI := isInterval_Ico hlt
  have hl : len (Ico (m : ℝ) (m + 1)) = 1 := by rw [len_Ico hlt]; ring
  have hS : ∀ k ∈ {k : ℕ | 5 ≤ k}, 5 ≤ k := fun k hk => hk
  constructor
  · have hsub : (⋃ k ∈ Finset.Ico (4 ^ m) (4 ^ (m + 1)), spike (position k) k) ⊆
        tent (Ico (m : ℝ) (m + 1)) := by
      refine iUnion₂_subset fun k hk z hz => ?_
      have h5 := five_le_of_mem hm hk
      rw [position_of_mem hk] at hz
      have h1 : z.re ∈ Icc _ _ := hz.1
      have h2 : z.im ∈ Ioc _ _ := hz.2
      have h3 : ((1 : ℝ) / 8) ^ k ≤ (1 / 8) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h5
      have h4 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      norm_num at h3
      refine ⟨⟨h1.1, h1.2.trans_lt ?_⟩, ⟨spike_subset _ _ hz, ?_⟩⟩
      · have : (0 : ℝ) < (1 / 8) ^ k := by positivity
        nlinarith
      · rw [hl]; exact h2.2.trans h4
    have hw : weighted (fun z => towerWeight z * towerWeight z) (tent (Ico (m : ℝ) (m + 1))) =
        ∫⁻ z in tent (Ico (m : ℝ) (m + 1)), ENNReal.ofReal (towerWeight z * towerWeight z) := by
      rw [weighted, withDensity_apply _ hI.measurableSet_tent,
        Measure.restrict_restrict hI.measurableSet_tent, inter_eq_left.2 (tent_subset _)]
    rw [← hw]
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [measure_biUnion_finset ?_ fun k _ => measurableSet_spike _ _]
    · unfold towerWeight
      rw [Finset.sum_congr rfl fun k hk =>
        weighted_spike (a := position) hS (k := k) (five_le_of_mem hm hk), Finset.sum_const,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), card_tower]
      congr 1; field_simp; norm_num
    · intro j _ k _ hjk
      exact disjoint_left.2 fun z hj hk => hjk (level_unique hj.2 hk.2)
  · have h := avg_spikeWeight_le position {k | 5 ≤ k} hI
    rw [avg, hI.volume_tent, hl] at h
    simp only [one_pow, ENNReal.ofReal_one, inv_one, one_mul] at h
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h
    rw [Real.eNorm_of_nonneg (zero_le_one.trans (one_le_spikeWeight _ _ z))]; rfl

end BergmanMixedWeak
