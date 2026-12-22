import BergmanMixedWeak.Kernel

/-! # Lower bounds for the weak norm -/

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate

namespace BergmanMixedWeak

theorem normL1_eq {f : ℂ → ℂ} {σ : ℂ → ℝ} (hσ : Measurable σ) :
    normL1 f σ = ∫⁻ z in upperHalf, ENNReal.ofReal (σ z) * ‖f z‖ₑ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hσ.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- If `u, v ≥ 1` and `f ∈ L¹(ℍ, uv)`, then `f v` is integrable, so that `P(f v)` is given by an
absolutely convergent integral. -/
theorem integrableOn_mul_of_memL1 {u v : ℂ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu1 : ∀ z, 1 ≤ u z) (hv1 : ∀ z, 1 ≤ v z) {f : ℂ → ℂ} (hf : MemL1 f fun z => u z * v z) :
    IntegrableOn (fun w => f w * v w) upperHalf := by
  refine ⟨hf.1.mul (Complex.measurable_ofReal.comp hv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (lintegral_mono fun w => ?_) (normL1_eq (hu.mul hv) ▸ hf.2)
  have hv0 : 0 ≤ v w := zero_le_one.trans (hv1 w)
  rw [eNorm_mul, mul_comm]
  gcongr
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hv0]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hv0 (hu1 w))

/-- A function which exceeds `t` on `n` rectangles has weak norm at least `t n / (36π)`. -/
theorem normWeak_ge {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {F : Finset ℕ}
    (hF : ∀ k ∈ F, k ∈ S) {t : ℝ} (ht : 0 < t) {G : ℂ → ℝ≥0∞}
    (hG : ∀ k ∈ F, ∀ z ∈ spike (a k) k, ENNReal.ofReal t < G z) :
    ENNReal.ofReal (t * (F.card / (36 * Real.pi))) ≤
      normWeak G (fun z => spikeWeight a S z * spikeWeight a S z) := by
  have hpi := Real.pi_pos
  refine le_trans ?_ (le_iSup₂ (f := fun (t : ℝ) (_ : 0 < t) => ENNReal.ofReal t *
    weighted (fun z => spikeWeight a S z * spikeWeight a S z)
      {z | z ∈ upperHalf ∧ ENNReal.ofReal t < G z}) t ht)
  rw [ENNReal.ofReal_mul ht.le]
  gcongr
  have hsub : (⋃ k ∈ F, spike (a k) k) ⊆ {z | z ∈ upperHalf ∧ ENNReal.ofReal t < G z} :=
    iUnion₂_subset fun k hk z hz => ⟨spike_subset _ _ hz, hG k hk z hz⟩
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [measure_biUnion_finset ?_ fun k _ => measurableSet_spike _ _]
  · rw [Finset.sum_congr rfl fun k hk => weighted_spike (a := a) hS (hF k hk), Finset.sum_const,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · intro j _ k _ hjk
    exact disjoint_left.2 fun z hj hk => hjk (level_unique hj.2 hk.2)

theorem enorm_inv_weight {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {k : ℕ} (hk : k ∈ S)
    {z : ℂ} (hz : z ∈ spike (a k) k) :
    ‖(spikeWeight a S z)⁻¹‖ₑ = ENNReal.ofReal (18 * Real.pi / 4 ^ k) := by
  have hpi := Real.pi_pos
  rw [spikeWeight_of_mem hS hk hz, height, inv_div, Real.eNorm_of_nonneg (by positivity)]

/-- The lower bound for `v⁻¹ P⁺(f v)` on the rectangles at position `c`. -/
theorem mixedPos_gt {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {f : ℂ → ℂ} {c s : ℝ} (hs : 0 < s)
    {N : ℕ} (hf : ∀ᵐ w ∂(volume.restrict upperHalf), ENNReal.ofReal s * bump c N w ≤ ‖f w‖ₑ)
    {k : ℕ} (hk : k ∈ S) (hN : k < N) (hc : a k = c) {z : ℂ} (hz : z ∈ spike (a k) k) :
    ENNReal.ofReal (6 * s) < mixedPos (spikeWeight a S) f z := by
  have hpi := Real.pi_pos
  have hg : ∀ᵐ w ∂(volume.restrict upperHalf),
      ENNReal.ofReal s * bump c N w ≤ ‖f w * (spikeWeight a S w : ℂ)‖ₑ := by
    filter_upwards [hf] with w hw
    refine hw.trans ?_
    rw [eNorm_mul]
    refine le_mul_of_one_le_right' ?_
    have h1 := one_le_spikeWeight a S w
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ENNReal.one_le_ofReal.2 h1
  have h := posBergman_ge hs.le (hS k hk) hN hg (hc ▸ hz)
  rw [mixedPos, enorm_inv_weight hS hk hz]
  refine lt_of_lt_of_le ?_ (mul_le_mul' le_rfl h)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have : 18 * Real.pi / 4 ^ k * (1 / Real.pi * (s * (36 / 100 * 4 ^ k))) = 648 / 100 * s := by
    field_simp; norm_num
  rw [this]; linarith

/-- The weight is `1` on a test rectangle, if the rectangle of level `N` is not to the left of `c`. -/
theorem spikeWeight_testBox {a : ℕ → ℝ} {S : Set ℕ} {c : ℝ} {N : ℕ} (hN : N ∈ S → c ≤ a N) {w : ℂ}
    (hw : w ∈ testBox c N) : spikeWeight a S w = 1 := by
  refine spikeWeight_of_notMem fun k hk hwk => ?_
  have hkN : k = N := level_unique hwk.2 hw.2
  subst hkN
  have h1 : w.re ∈ Icc _ _ := hwk.1
  have h2 : w.re ∈ Ico _ _ := hw.1
  linarith [h1.1, h2.2, hN hk]

theorem testFun_mul_weight {a : ℕ → ℝ} {S : Set ℕ} {c : ℝ} {N : ℕ} (hN : N ∈ S → c ≤ a N) :
    (fun w => testFun c N w * (spikeWeight a S w : ℂ)) = testFun c N := by
  funext w
  by_cases h : w ∈ testBox c N
  · rw [spikeWeight_testBox hN h]; simp
  · simp [testFun, bump, h]

/-- The lower bound for `v⁻¹ P(f v)` on the rectangles at position `c`. -/
theorem mixedProj_gt {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {c : ℝ} {N : ℕ}
    (hNS : N ∈ S → c ≤ a N) {k : ℕ} (hk : k ∈ S) (hN : k < N) (hc : a k = c) {z : ℂ}
    (hz : z ∈ spike (a k) k) :
    ENNReal.ofReal 6 < mixedProj (spikeWeight a S) (testFun c N) z := by
  have hpi := Real.pi_pos
  rw [mixedProj, testFun_mul_weight hNS, enorm_inv_weight hS hk hz]
  refine lt_of_lt_of_le ?_ (mul_le_mul' le_rfl (bergman_testFun_ge (hS k hk) hN (hc ▸ hz)))
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have : 18 * Real.pi / 4 ^ k * (1 / Real.pi * (36 / 100 * 4 ^ k)) = 648 / 100 := by
    field_simp; norm_num
  rw [this]; norm_num

theorem lintegral_bump_weighted {a : ℕ → ℝ} {S : Set ℕ} {c : ℝ} {N : ℕ} (hN : N ∈ S → c ≤ a N) :
    ∫⁻ w in upperHalf, ENNReal.ofReal (spikeWeight a S w * spikeWeight a S w) * bump c N w = 1 := by
  rw [← lintegral_bump c N]
  refine lintegral_congr fun w => ?_
  by_cases h : w ∈ testBox c N
  · rw [spikeWeight_testBox hN h]; simp
  · simp [bump, h]

theorem normL1_testFun {a : ℕ → ℝ} {S : Set ℕ} {c : ℝ} {N : ℕ} (hN : N ∈ S → c ≤ a N) :
    normL1 (testFun c N) (fun z => spikeWeight a S z * spikeWeight a S z) = 1 := by
  rw [normL1_eq (σ := fun z => spikeWeight a S z * spikeWeight a S z) ((measurable_spikeWeight a S).mul (measurable_spikeWeight a S))]
  simp_rw [enorm_testFun]
  exact lintegral_bump_weighted hN

theorem memL1_testFun {a : ℕ → ℝ} {S : Set ℕ} {c : ℝ} {N : ℕ} (hN : N ∈ S → c ≤ a N) :
    MemL1 (testFun c N) (fun z => spikeWeight a S z * spikeWeight a S z) :=
  ⟨(measurable_testFun c N).aestronglyMeasurable, by
    rw [normL1_testFun hN]; exact ENNReal.one_lt_top⟩

end BergmanMixedWeak
