import BergmanMixedWeak.Weight

/-! # The Bergman kernel and the test functions -/

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate

namespace BergmanMixedWeak

/-- The support of the test function: a rectangle at height of level `N`, to the left of `c`. -/
noncomputable def testBox (c : ℝ) (N : ℕ) : Set ℂ :=
  Ico (c - (1 / 2) ^ N / 8) c ×ℂ Ioc ((1 / 2) ^ N / 2) ((1 / 2) ^ N)

/-- The normalised indicator function of the test rectangle, with values in `[0, ∞]`. -/
noncomputable def bump (c : ℝ) (N : ℕ) : ℂ → ℝ≥0∞ :=
  (testBox c N).indicator fun _ => (volume (testBox c N))⁻¹

/-- The test function `|H|⁻¹ 1_H`. -/
noncomputable def testFun (c : ℝ) (N : ℕ) (w : ℂ) : ℂ := ((bump c N w).toReal : ℂ)

theorem measurableSet_testBox (c : ℝ) (N : ℕ) : MeasurableSet (testBox c N) :=
  measurableSet_rect measurableSet_Ico measurableSet_Ioc

theorem testBox_subset (c : ℝ) (N : ℕ) : testBox c N ⊆ upperHalf := fun z hz =>
  lt_trans (by positivity) (show _ < z.im from hz.2.1)

theorem volume_testBox (c : ℝ) (N : ℕ) :
    volume (testBox c N) = ENNReal.ofReal ((1 / 4) ^ N / 16) := by
  rw [testBox, volume_rect, Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_mul]
  · congr 1
    have h : ((1 : ℝ) / 4) ^ N = (1 / 2) ^ N * (1 / 2) ^ N := by rw [← mul_pow]; norm_num
    rw [h]; ring
  · have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    linarith

theorem volume_testBox_ne_zero (c : ℝ) (N : ℕ) : volume (testBox c N) ≠ 0 := by
  rw [volume_testBox]; simp

theorem volume_testBox_ne_top (c : ℝ) (N : ℕ) : volume (testBox c N) ≠ ∞ := by
  rw [volume_testBox]; exact ENNReal.ofReal_ne_top

theorem measurable_bump (c : ℝ) (N : ℕ) : Measurable (bump c N) :=
  measurable_const.indicator (measurableSet_testBox c N)

theorem bump_ne_top (c : ℝ) (N : ℕ) (w : ℂ) : bump c N w ≠ ∞ := by
  unfold bump
  by_cases h : w ∈ testBox c N
  · rw [indicator_of_mem h]; exact ENNReal.inv_ne_top.2 (volume_testBox_ne_zero c N)
  · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top

theorem lintegral_bump (c : ℝ) (N : ℕ) : ∫⁻ w in upperHalf, bump c N w = 1 := by
  rw [bump, lintegral_indicator_const (measurableSet_testBox c N),
    Measure.restrict_apply (measurableSet_testBox c N), inter_eq_left.2 (testBox_subset c N),
    ENNReal.inv_mul_cancel (volume_testBox_ne_zero c N) (volume_testBox_ne_top c N)]

theorem enorm_testFun (c : ℝ) (N : ℕ) (w : ℂ) : ‖testFun c N w‖ₑ = bump c N w := by
  rw [testFun, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (bump_ne_top c N w)]

theorem measurable_testFun (c : ℝ) (N : ℕ) : Measurable (testFun c N) :=
  Complex.measurable_ofReal.comp (measurable_bump c N).ennreal_toReal

theorem integrableOn_testFun (c : ℝ) (N : ℕ) : IntegrableOn (testFun c N) upperHalf := by
  refine ⟨(measurable_testFun c N).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [enorm_testFun]
  rw [lintegral_bump]; exact ENNReal.one_lt_top

/-- The lower bound for the real part of the kernel of `P` between a rectangle of the weight and a test
rectangle of higher level. -/
theorem kernel_re_ge {c : ℝ} {k N : ℕ} (hk : 5 ≤ k) (hN : k < N) {z w : ℂ} (hz : z ∈ spike c k)
    (hw : w ∈ testBox c N) : 36 / 100 * 4 ^ k ≤ (-((z - conj w) ^ 2)⁻¹).re := by
  have hz1 : z.re ∈ Icc _ _ := hz.1
  have hz2 : z.im ∈ Ioc _ _ := hz.2
  have hw1 : w.re ∈ Ico _ _ := hw.1
  have hw2 : w.im ∈ Ioc _ _ := hw.2
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  set q : ℝ := (1 / 2) ^ k with hq
  set r : ℝ := (1 / 2) ^ N with hr
  have hq0 : 0 < q := by positivity
  have hr0 : 0 < r := by positivity
  have hrq : r ≤ q / 2 := by
    have : r ≤ (1 / 2) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    rw [pow_succ] at this; linarith
  have h8 : 18 * Real.pi * (1 / 8) ^ k ≤ q / 8 := by
    have e : ((1 : ℝ) / 8) ^ k = q * (1 / 4) ^ k := by rw [hq, ← mul_pow]; norm_num
    have e2 : ((1 : ℝ) / 4) ^ k ≤ (1 / 4) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at e2
    have e3 : 18 * Real.pi * (1 / 4) ^ k ≤ 1 / 8 := by
      have : (0 : ℝ) < (1 / 4) ^ k := by positivity
      nlinarith
    rw [e]; nlinarith
  set X : ℝ := z.re - w.re with hX
  set Y : ℝ := z.im + w.im with hY
  have hX0 : 0 ≤ X := by linarith [hz1.1, hw1.2]
  have hX1 : X ≤ Y / 4 := by linarith [hz1.2, hw1.1, hz2.1, hw2.1]
  have hY0 : 0 < Y := by linarith [hz2.1, hw2.1]
  have hY1 : Y ≤ 3 / 2 * q := by linarith [hz2.2, hw2.2]
  have hre : (-((z - conj w) ^ 2)⁻¹).re = (Y ^ 2 - X ^ 2) / (X ^ 2 + Y ^ 2) ^ 2 := by
    have h1 : (z - conj w).re = X := by simp [hX]
    have h2 : (z - conj w).im = Y := by simp [hY]
    rw [Complex.neg_re, Complex.inv_re, map_pow, Complex.normSq_apply, h1, h2, sq (z - conj w),
      Complex.mul_re, h1, h2]
    rw [← neg_div]; congr 1 <;> ring
  have h4 : (4 : ℝ) ^ k = 1 / q ^ 2 := by
    rw [hq, ← pow_mul, mul_comm k 2, pow_mul, one_div, ← inv_pow]; norm_num
  rw [hre, h4, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have a1 : X ^ 2 ≤ Y ^ 2 / 16 := by nlinarith
  have a2 : Y ^ 2 ≤ 9 / 4 * q ^ 2 := by nlinarith
  have a3 : (X ^ 2 + Y ^ 2) ^ 2 ≤ (17 / 16 * Y ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have a4 : Y ^ 2 * Y ^ 2 ≤ Y ^ 2 * (9 / 4 * q ^ 2) := mul_le_mul_of_nonneg_left a2 (by positivity)
  have a5 : 15 / 16 * Y ^ 2 * q ^ 2 ≤ (Y ^ 2 - X ^ 2) * q ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a6 : 0 ≤ Y ^ 2 * q ^ 2 := by positivity
  nlinarith

theorem kernel_enorm_ge {c : ℝ} {k N : ℕ} (hk : 5 ≤ k) (hN : k < N) {z w : ℂ} (hz : z ∈ spike c k)
    (hw : w ∈ testBox c N) : ENNReal.ofReal (36 / 100 * 4 ^ k) ≤ ‖((z - conj w) ^ 2)⁻¹‖ₑ := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((kernel_re_ge hk hN hz hw).trans ?_)
  rw [← norm_neg]
  exact Complex.re_le_norm _

theorem kernel_norm_le {z w : ℂ} (hz : 0 < z.im) (hw : w ∈ upperHalf) :
    ‖((z - conj w) ^ 2)⁻¹‖ ≤ (z.im ^ 2)⁻¹ := by
  have hw : 0 < w.im := hw
  rw [norm_inv, norm_pow]
  have h : z.im ≤ ‖z - conj w‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    exact le_trans (by linarith) (le_abs_self _)
  gcongr

theorem measurable_kernel (z : ℂ) : Measurable fun w : ℂ => ((z - conj w) ^ 2)⁻¹ := by
  have : Measurable fun w : ℂ => conj w := Complex.continuous_conj.measurable
  exact ((measurable_const.sub this).pow_const 2).inv

/-- The integral defining `P g (z)` converges absolutely for every integrable `g` and every `z` in
the half-plane. -/
theorem integrable_bergman {g : ℂ → ℂ} (hg : IntegrableOn g upperHalf) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun w => g w * ((z - conj w) ^ 2)⁻¹) upperHalf := by
  refine Integrable.mul_bdd (c := (z.im ^ 2)⁻¹) hg (measurable_kernel z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_upperHalf] with w hw using kernel_norm_le hz hw

/-- `P⁺ g (z)` is finite for every integrable `g` and every `z` in the half-plane. -/
theorem posBergman_lt_top {g : ℂ → ℂ} (hg : IntegrableOn g upperHalf) {z : ℂ} (hz : 0 < z.im) :
    posBergman g z < ∞ := by
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have := (integrable_bergman hg hz).2
  rw [hasFiniteIntegral_iff_eNorm] at this
  simpa only [eNorm_mul] using this

/-- `|P g| ≤ P⁺ g`. -/
theorem enorm_bergman_le (g : ℂ → ℂ) (z : ℂ) : ‖bergman g z‖ₑ ≤ posBergman g z := by
  have hpi := Real.pi_pos
  rw [bergman, posBergman, eNorm_mul, eNorm_neg]
  refine mul_le_mul' ?_ ?_
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul]

theorem posBergman_ge {g : ℂ → ℂ} {c s : ℝ} (hs : 0 ≤ s) {k N : ℕ} (hk : 5 ≤ k) (hN : k < N)
    (hg : ∀ᵐ w ∂(volume.restrict upperHalf), ENNReal.ofReal s * bump c N w ≤ ‖g w‖ₑ)
    {z : ℂ} (hz : z ∈ spike c k) :
    ENNReal.ofReal (1 / Real.pi * (s * (36 / 100 * 4 ^ k))) ≤ posBergman g z := by
  have hpi := Real.pi_pos
  rw [posBergman, ENNReal.ofReal_mul (by positivity)]
  gcongr
  have h1 : ENNReal.ofReal (s * (36 / 100 * 4 ^ k)) =
      ∫⁻ w in upperHalf, ENNReal.ofReal s * bump c N w * ENNReal.ofReal (36 / 100 * 4 ^ k) := by
    rw [lintegral_mul_const _ ((measurable_bump c N).const_mul _),
      lintegral_const_mul _ (measurable_bump c N), lintegral_bump, mul_one, ENNReal.ofReal_mul hs]
  rw [h1]
  refine lintegral_mono_ae ?_
  filter_upwards [hg] with w hw
  by_cases h : w ∈ testBox c N
  · exact mul_le_mul' hw (kernel_enorm_ge hk hN hz h)
  · simp [bump, h]

theorem bergman_testFun_ge {c : ℝ} {k N : ℕ} (hk : 5 ≤ k) (hN : k < N) {z : ℂ}
    (hz : z ∈ spike c k) :
    ENNReal.ofReal (1 / Real.pi * (36 / 100 * 4 ^ k)) ≤ ‖bergman (testFun c N) z‖ₑ := by
  have hpi := Real.pi_pos
  have hz0 : 0 < z.im := spike_subset c k hz
  have hint := integrable_bergman (integrableOn_testFun c N) hz0
  have hr : ∫ w in upperHalf, (bump c N w).toReal = 1 := by
    rw [integral_toReal (measurable_bump c N).aemeasurable
      (ae_of_all _ fun w => (bump_ne_top c N w).lt_top), lintegral_bump, ENNReal.toReal_one]
  have hrint : IntegrableOn (fun w => (bump c N w).toReal) upperHalf :=
    integrable_toReal_of_lintegral_ne_top (measurable_bump c N).aemeasurable
      (by rw [lintegral_bump]; exact ENNReal.one_ne_top)
  have key : 36 / 100 * 4 ^ k ≤
      (-∫ w in upperHalf, testFun c N w * ((z - conj w) ^ 2)⁻¹).re := by
    have e : (-∫ w in upperHalf, testFun c N w * ((z - conj w) ^ 2)⁻¹).re =
        ∫ w in upperHalf, (-(testFun c N w * ((z - conj w) ^ 2)⁻¹)).re := by
      rw [← integral_neg]
      exact (integral_re hint.neg).symm
    rw [e]
    calc (36 / 100 * 4 ^ k : ℝ) = ∫ w in upperHalf, (bump c N w).toReal * (36 / 100 * 4 ^ k) := by
          rw [integral_mul_const, hr, one_mul]
      _ ≤ _ := by
          refine integral_mono (hrint.mul_const _) hint.neg.re fun w => ?_
          have h2 : (-(testFun c N w * ((z - conj w) ^ 2)⁻¹)).re =
              (bump c N w).toReal * (-((z - conj w) ^ 2)⁻¹).re := by
            rw [testFun, ← mul_neg, Complex.re_ofReal_mul]
          change _ ≤ (-(testFun c N w * ((z - conj w) ^ 2)⁻¹)).re
          rw [h2]
          by_cases h : w ∈ testBox c N
          · exact mul_le_mul_of_nonneg_left (kernel_re_ge hk hN hz h) ENNReal.toReal_nonneg
          · simp [bump, h]
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : bergman (testFun c N) z =
      ((1 / Real.pi : ℝ) : ℂ) * -∫ w in upperHalf, testFun c N w * ((z - conj w) ^ 2)⁻¹ := by
    rw [bergman]; ring
  rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (key.trans (Complex.re_le_norm _)) (by positivity)

end BergmanMixedWeak
