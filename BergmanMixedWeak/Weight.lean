import BergmanMixedWeak.Definitions

/-! # The weights

For every level `k` in a set `S` of integers `≥ 5` there is one thin rectangle at height between
`2^{-k-1}` and `2^{-k}`, with horizontal position `a k`. The weight is `4^k/(18π)` on this rectangle
and `1` elsewhere. Its averages over Carleson tents are at most `11/3`, for all positions. -/

open MeasureTheory Set Complex
open scoped ENNReal

namespace BergmanMixedWeak

/-- The rectangle `[a, a + 18π 8^{-k}] × (2^{-k-1}, 2^{-k}]`. -/
noncomputable def spike (a : ℝ) (k : ℕ) : Set ℂ :=
  Icc a (a + 18 * Real.pi * (1 / 8) ^ k) ×ℂ Ioc ((1 / 2) ^ k / 2) ((1 / 2) ^ k)

/-- The value of the weight on the rectangle of level `k`. -/
noncomputable def height (k : ℕ) : ℝ := 4 ^ k / (18 * Real.pi)

/-- The excess of the weight over `1`. -/
noncomputable def excess (a : ℕ → ℝ) (S : Set ℕ) (z : ℂ) : ℝ≥0∞ :=
  ∑' k : ℕ, (S.indicator (fun _ => (1 : ℝ≥0∞)) k) *
    (spike (a k) k).indicator (fun _ => ENNReal.ofReal (height k - 1)) z

/-- The weight with positions `a` and set of levels `S`. -/
noncomputable def spikeWeight (a : ℕ → ℝ) (S : Set ℕ) (z : ℂ) : ℝ := 1 + (excess a S z).toReal

theorem measurableSet_spike (a : ℝ) (k : ℕ) : MeasurableSet (spike a k) :=
  measurableSet_rect measurableSet_Icc measurableSet_Ioc

theorem volume_spike (a : ℝ) (k : ℕ) :
    volume (spike a k) = ENNReal.ofReal (9 * Real.pi * (1 / 16) ^ k) := by
  have := Real.pi_pos
  rw [spike, volume_rect, Real.volume_Icc, Real.volume_Ioc, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : ((1 : ℝ) / 16) ^ k = (1 / 8) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  rw [h]; ring

theorem spike_subset (a : ℝ) (k : ℕ) : spike a k ⊆ upperHalf := fun z hz =>
  lt_trans (by positivity) (show _ < z.im from hz.2.1)

/-- The heights of rectangles of different levels are disjoint. -/
theorem level_unique {j k : ℕ} {y : ℝ} (hj : y ∈ Ioc ((1 / 2 : ℝ) ^ j / 2) ((1 / 2) ^ j))
    (hk : y ∈ Ioc ((1 / 2 : ℝ) ^ k / 2) ((1 / 2) ^ k)) : j = k := by
  have key : ∀ {i l : ℕ}, y ∈ Ioc ((1 / 2 : ℝ) ^ i / 2) ((1 / 2) ^ i) →
      y ∈ Ioc ((1 / 2 : ℝ) ^ l / 2) ((1 / 2) ^ l) → ¬ i < l := by
    intro i l hi hl h
    have h1 : ((1 : ℝ) / 2) ^ l ≤ (1 / 2) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    rw [pow_succ] at h1
    linarith [hi.1, hl.2]
  exact le_antisymm (not_lt.1 (key hk hj)) (not_lt.1 (key hj hk))

theorem one_le_height {k : ℕ} (hk : 5 ≤ k) : 1 ≤ height k := by
  have h1 := Real.pi_pos
  have h2 := Real.pi_lt_four
  rw [height, le_div_iff₀ (by positivity)]
  have : (4 : ℝ) ^ 5 ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at this
  linarith

theorem excess_of_mem {a : ℕ → ℝ} {S : Set ℕ} {k : ℕ} {z : ℂ} (hk : k ∈ S)
    (hz : z ∈ spike (a k) k) : excess a S z = ENNReal.ofReal (height k - 1) := by
  rw [excess, tsum_eq_single k]
  · simp [hk, hz]
  · intro j hj
    rw [indicator_of_notMem (s := spike (a j) j) (fun h => hj (level_unique h.2 hz.2)), mul_zero]

theorem excess_of_notMem {a : ℕ → ℝ} {S : Set ℕ} {z : ℂ} (h : ∀ k ∈ S, z ∉ spike (a k) k) :
    excess a S z = 0 := by
  rw [excess, tsum_eq_zero_iff]
  intro k
  by_cases hk : k ∈ S
  · simp [h k hk]
  · simp [hk]

theorem excess_ne_top (a : ℕ → ℝ) (S : Set ℕ) (z : ℂ) : excess a S z ≠ ∞ := by
  by_cases h : ∃ k ∈ S, z ∈ spike (a k) k
  · obtain ⟨k, hk, hz⟩ := h
    rw [excess_of_mem hk hz]; exact ENNReal.ofReal_ne_top
  · push Not at h
    rw [excess_of_notMem h]; exact ENNReal.zero_ne_top

theorem spikeWeight_of_mem {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {k : ℕ} {z : ℂ}
    (hk : k ∈ S) (hz : z ∈ spike (a k) k) : spikeWeight a S z = height k := by
  rw [spikeWeight, excess_of_mem hk hz,
    ENNReal.toReal_ofReal (by linarith [one_le_height (hS k hk)])]
  ring

theorem spikeWeight_of_notMem {a : ℕ → ℝ} {S : Set ℕ} {z : ℂ}
    (h : ∀ k ∈ S, z ∉ spike (a k) k) : spikeWeight a S z = 1 := by
  rw [spikeWeight, excess_of_notMem h]; simp

theorem one_le_spikeWeight (a : ℕ → ℝ) (S : Set ℕ) (z : ℂ) : 1 ≤ spikeWeight a S z :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem measurable_excess (a : ℕ → ℝ) (S : Set ℕ) : Measurable (excess a S) :=
  Measurable.tsum fun k =>
    (measurable_const.indicator (measurableSet_spike (a k) k)).const_mul _

theorem measurable_spikeWeight (a : ℕ → ℝ) (S : Set ℕ) : Measurable (spikeWeight a S) :=
  (measurable_excess a S).ennreal_toReal.const_add 1

theorem enorm_spikeWeight (a : ℕ → ℝ) (S : Set ℕ) (z : ℂ) :
    ‖spikeWeight a S z‖ₑ = 1 + excess a S z := by
  rw [Real.eNorm_of_nonneg (zero_le_one.trans (one_le_spikeWeight a S z)), spikeWeight,
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (excess_ne_top a S z)]

/-- A geometric sum over the levels below a given height. -/
theorem sum_levels_le {l : ℝ} (hl : 0 < l) :
    ∑' k : ℕ, ENNReal.ofReal (if (1 / 2 : ℝ) ^ k / 2 < l then (1 / 4) ^ k / 2 else 0) ≤
      ENNReal.ofReal (8 / 3 * l ^ 2) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set g : ℕ → ℝ := fun k => min ((1 / 4) ^ k) (4 * l ^ 2) with hg
  have hstep : ∀ k, (if (1 / 2 : ℝ) ^ k / 2 < l then (1 / 4 : ℝ) ^ k / 2 else 0) ≤
      2 / 3 * (g k - g (k + 1)) := by
    intro k
    have hp : (0 : ℝ) < (1 / 4) ^ k := by positivity
    have hanti : g (k + 1) ≤ (1 / 4) ^ k / 4 := (min_le_left _ _).trans (by rw [pow_succ]; linarith)
    split_ifs with h
    · have h2 : ((1 : ℝ) / 4) ^ k ≤ 4 * l ^ 2 := by
        have : ((1 : ℝ) / 4) ^ k = ((1 / 2) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h3 : (0 : ℝ) < (1 / 2) ^ k := by positivity
        rw [this]; nlinarith
      have h4 : g k = (1 / 4) ^ k := min_eq_left h2
      rw [h4]; linarith
    · have : g (k + 1) ≤ g k := min_le_min_right _ (by rw [pow_succ]; linarith)
      linarith
  calc _ ≤ ∑ k ∈ Finset.range n, 2 / 3 * (g k - g (k + 1)) := Finset.sum_le_sum fun k _ => hstep k
    _ = 2 / 3 * (g 0 - g n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 8 / 3 * l ^ 2 := by
      have h0 : g 0 ≤ 4 * l ^ 2 := min_le_right _ _
      have hn : 0 ≤ g n := le_min (by positivity) (by positivity)
      linarith

theorem lintegral_excess_tent (a : ℕ → ℝ) (S : Set ℕ) {I : Set ℝ} (hI : IsInterval I) :
    ∫⁻ z in tent I, excess a S z ≤ ENNReal.ofReal (8 / 3 * len I ^ 2) := by
  have hpi := Real.pi_pos
  unfold excess
  rw [lintegral_tsum fun k =>
    ((measurable_const.indicator (measurableSet_spike (a k) k)).const_mul _).aemeasurable]
  refine le_trans (tsum_le_tsum fun k => ?_) (sum_levels_le hI.len_pos)
  rw [lintegral_const_mul _ (measurable_const.indicator (measurableSet_spike (a k) k))]
  refine (mul_le_of_le_one_left' (indicator_le (fun _ _ => le_rfl) k)).trans ?_
  rw [lintegral_indicator_const (measurableSet_spike (a k) k),
    Measure.restrict_apply (measurableSet_spike (a k) k)]
  split_ifs with h
  · calc _ ≤ ENNReal.ofReal (height k) * ENNReal.ofReal (9 * Real.pi * (1 / 16) ^ k) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_
          rw [← volume_spike (a k) k]; exact measure_mono inter_subset_left
      _ = ENNReal.ofReal ((1 / 4) ^ k / 2) := by
          rw [← ENNReal.ofReal_mul (by unfold height; positivity)]
          congr 1
          have h1 : ((1 : ℝ) / 4) ^ k = 4 ^ k * (1 / 16) ^ k := by rw [← mul_pow]; norm_num
          rw [h1, height]; field_simp; norm_num
      _ ≤ _ := le_rfl
  · have : spike (a k) k ∩ tent I = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hz hz'
      exact h (lt_of_lt_of_le hz.2.1 hz'.2.2)
    simp [this]

/-- The weight is integrable on every tent. -/
theorem lintegral_tent_lt_top (a : ℕ → ℝ) (S : Set ℕ) {I : Set ℝ} (hI : IsInterval I) :
    ∫⁻ z in tent I, ‖spikeWeight a S z‖ₑ < ∞ := by
  simp_rw [enorm_spikeWeight]
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, hI.volume_tent]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    (lintegral_excess_tent a S hI).trans_lt ENNReal.ofReal_lt_top⟩

theorem avg_spikeWeight_le (a : ℕ → ℝ) (S : Set ℕ) {I : Set ℝ} (hI : IsInterval I) :
    avg (spikeWeight a S) (tent I) ≤ ENNReal.ofReal (11 / 3) := by
  have hl := hI.len_pos
  have h1 : ∫⁻ z in tent I, ‖spikeWeight a S z‖ₑ ≤
      ENNReal.ofReal (len I ^ 2) * ENNReal.ofReal (11 / 3) := by
    simp_rw [enorm_spikeWeight]
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul, hI.volume_tent]
    calc _ ≤ ENNReal.ofReal (len I ^ 2) + ENNReal.ofReal (8 / 3 * len I ^ 2) :=
          add_le_add_right (lintegral_excess_tent a S hI) _
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  rw [avg, hI.volume_tent]
  calc _ ≤ (ENNReal.ofReal (len I ^ 2))⁻¹ *
        (ENNReal.ofReal (len I ^ 2) * ENNReal.ofReal (11 / 3)) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using by positivity) ENNReal.ofReal_ne_top,
        one_mul]

/-- The `B₁` characteristic is at most `11/3`, for all positions and all sets of levels. -/
theorem charB1_spikeWeight_le (a : ℕ → ℝ) (S : Set ℕ) :
    charB1 (spikeWeight a S) ≤ ENNReal.ofReal (11 / 3) := by
  refine iSup₂_le fun I hI => ?_
  refine (mul_le_mul' (avg_spikeWeight_le a S hI) (essSup_le_of_ae_le 1 (ae_of_all _ fun z => ?_))).trans
    (mul_one _).le
  have h := one_le_spikeWeight a S z
  change ‖(spikeWeight a S z)⁻¹‖ₑ ≤ 1
  rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ h

/-- The `B_∞` characteristic is at most `11/3`, for all positions and all sets of levels. -/
theorem charBinf_spikeWeight_le (a : ℕ → ℝ) (S : Set ℕ) :
    charBinf (spikeWeight a S) ≤ ENNReal.ofReal (11 / 3) := by
  refine iSup₂_le fun I hI => ?_
  have hM : ∀ z, maximal ((tent I).indicator (spikeWeight a S)) z ≤ ENNReal.ofReal (11 / 3) := by
    intro z
    refine iSup₂_le fun J hJ => indicator_le' (g := fun _ => ENNReal.ofReal (11 / 3))
      (fun _ _ => ?_) (fun _ _ => zero_le) z
    refine le_trans ?_ (avg_spikeWeight_le a S hJ)
    unfold avg
    gcongr with w
    rw [eNorm_indicator_eq_indicator_eNorm]
    exact indicator_le_self _ _ w
  have hQ : volume (tent I) ≤ ∫⁻ z in tent I, ‖spikeWeight a S z‖ₑ := by
    rw [← setLIntegral_one]
    refine lintegral_mono fun z => ?_
    rw [enorm_spikeWeight]; exact le_self_add
  have hfin : ∫⁻ z in tent I, ‖spikeWeight a S z‖ₑ ≠ ∞ := (lintegral_tent_lt_top a S hI).ne
  rw [ite_eq_right hfin]
  calc _ ≤ (volume (tent I))⁻¹ * ∫⁻ _ in tent I, ENNReal.ofReal (11 / 3) := by
        gcongr with z
        exact hM z
    _ = _ := by
        rw [setLIntegral_const, mul_comm (ENNReal.ofReal (11 / 3)), ← mul_assoc,
          ENNReal.inv_mul_cancel, one_mul]
        · rw [hI.volume_tent]; simpa using hI.len_pos.ne'
        · rw [hI.volume_tent]; exact ENNReal.ofReal_ne_top

/-- If only finitely many positions of levels in `S` lie in each bounded set, the weight is bounded on
every tent. -/
theorem spikeWeight_bounded {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k)
    (ha : ∀ R : ℝ, {k | k ∈ S ∧ |a k| ≤ R}.Finite) {I : Set ℝ} (hI : IsInterval I) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ tent I, spikeWeight a S z ≤ M := by
  obtain ⟨R, hR⟩ := hI.2.1.exists_norm_le
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ := (ha (R + 18 * Real.pi)).bddAbove
  refine ⟨max 1 (height n), le_max_left _ _, fun z hz => ?_⟩
  by_cases h : ∃ k ∈ S, z ∈ spike (a k) k
  · obtain ⟨k, hk, hzk⟩ := h
    rw [spikeWeight_of_mem hS hk hzk]
    refine le_max_of_le_right ?_
    have hkn : k ≤ n := by
      refine hn ⟨hk, ?_⟩
      have h1 := abs_le.1 (hR z.re hz.1)
      have h2 : z.re ∈ Icc _ _ := hzk.1
      have h3 : ((1 : ℝ) / 8) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : 18 * Real.pi * (1 / 8) ^ k ≤ 18 * Real.pi := mul_le_of_le_one_right (by positivity) h3
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    unfold height
    gcongr
    norm_num
  · push Not at h
    rw [spikeWeight_of_notMem h]; exact le_max_left _ _

theorem isWeight_spikeWeight {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k)
    (ha : ∀ R : ℝ, {k | k ∈ S ∧ |a k| ≤ R}.Finite) : IsWeight (spikeWeight a S) :=
  isWeight_of_bounded (measurable_spikeWeight a S)
    (fun z => zero_lt_one.trans_le (one_le_spikeWeight a S z)) fun _ hI =>
      let ⟨M, _, hM⟩ := spikeWeight_bounded hS ha hI
      ⟨M, hM⟩

theorem isWeight_spikeWeight_sq {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k)
    (ha : ∀ R : ℝ, {k | k ∈ S ∧ |a k| ≤ R}.Finite) :
    IsWeight (fun z => spikeWeight a S z * spikeWeight a S z) := by
  refine isWeight_of_bounded ((measurable_spikeWeight a S).mul (measurable_spikeWeight a S))
    (fun z => ?_) fun _ hI => ?_
  · have := one_le_spikeWeight a S z
    positivity
  · obtain ⟨M, h1, hM⟩ := spikeWeight_bounded hS ha hI
    refine ⟨M * M, fun z hz => ?_⟩
    have := one_le_spikeWeight a S z
    exact mul_le_mul (hM z hz) (hM z hz) (by linarith) (by linarith)

/-- Each rectangle has the same mass `1/(36π)` with respect to the square of the weight. -/
theorem weighted_spike {a : ℕ → ℝ} {S : Set ℕ} (hS : ∀ k ∈ S, 5 ≤ k) {k : ℕ} (hk : k ∈ S) :
    weighted (fun z => spikeWeight a S z * spikeWeight a S z) (spike (a k) k) =
      ENNReal.ofReal (1 / (36 * Real.pi)) := by
  have hpi := Real.pi_pos
  rw [weighted, withDensity_apply _ (measurableSet_spike _ _),
    Measure.restrict_restrict (measurableSet_spike _ _), inter_eq_left.2 (spike_subset _ _),
    setLIntegral_congr_fun (measurableSet_spike _ _)
      (g := fun _ => ENNReal.ofReal (height k * height k))
      (fun z hz => by simp only [spikeWeight_of_mem hS hk hz]),
    setLIntegral_const, volume_spike, ← ENNReal.ofReal_mul (mul_self_nonneg _)]
  congr 1
  have h1 : (1 : ℝ) = (4 ^ k) * 4 ^ k * (1 / 16) ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  rw [height]
  field_simp
  nlinarith [h1]

end BergmanMixedWeak
