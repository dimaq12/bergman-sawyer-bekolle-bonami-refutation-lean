import Mathlib

/-! # Weights, Carleson tents and Bergman operators on the upper half-plane -/

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate

namespace BergmanMixedWeak

/-- The upper half-plane, as a subset of `ℂ`. -/
def upperHalf : Set ℂ := {z | 0 < z.im}

/-- Bounded intervals of positive length, of any type (open, closed or half-open). -/
def IsInterval (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ Bornology.IsBounded I ∧ 0 < volume I

/-- The length of an interval. -/
noncomputable def len (I : Set ℝ) : ℝ := (volume I).toReal

/-- The Carleson tent `Q_I = I × (0, ℓ(I)]`. -/
noncomputable def tent (I : Set ℝ) : Set ℂ := I ×ℂ Ioc 0 (len I)

/-- The upper half `T_I = I × (ℓ(I)/2, ℓ(I)]` of the tent. -/
noncomputable def topHalf (I : Set ℝ) : Set ℂ := I ×ℂ Ioc (len I / 2) (len I)

/-- The average of `|f|` over `Q`. -/
noncomputable def avg (f : ℂ → ℝ) (Q : Set ℂ) : ℝ≥0∞ :=
  (volume Q)⁻¹ * ∫⁻ z in Q, ‖f z‖ₑ

/-- The maximal operator over Carleson tents. -/
noncomputable def maximal (f : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : IsInterval I), (tent I).indicator (fun _ => avg f (tent I)) z

/-- The `B₁` characteristic. -/
noncomputable def charB1 (σ : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : IsInterval I),
    avg σ (tent I) * essSup (fun z => ‖(σ z)⁻¹‖ₑ) (volume.restrict (tent I))

open scoped Classical in
/-- The `B_∞` characteristic. It is infinite if `σ` is not integrable on some tent; without this
clause such a tent would contribute the value `∞⁻¹ * ∞ = 0`. -/
noncomputable def charBinf (σ : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set ℝ) (_ : IsInterval I),
    if ∫⁻ z in tent I, ‖σ z‖ₑ = ∞ then ∞ else
      (∫⁻ z in tent I, ‖σ z‖ₑ)⁻¹ * ∫⁻ z in tent I, maximal ((tent I).indicator σ) z

/-- A weight: locally integrable on the half-plane and almost everywhere positive. -/
def IsWeight (σ : ℂ → ℝ) : Prop :=
  LocallyIntegrableOn σ upperHalf ∧ ∀ᵐ z ∂(volume.restrict upperHalf), 0 < σ z

/-- Bounded hyperbolic oscillation. -/
def BoundedHyperbolicOscillation (σ : ℂ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ I, IsInterval I → ∀ z ∈ topHalf I, ∀ w ∈ topHalf I, σ z ≤ c * σ w

/-- The measure `σ dA` on the half-plane. -/
noncomputable def weighted (σ : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict upperHalf).withDensity (fun z => ENNReal.ofReal (σ z))

/-- The norm of `L¹(ℍ, σ)`. -/
noncomputable def normL1 (f : ℂ → ℂ) (σ : ℂ → ℝ) : ℝ≥0∞ := ∫⁻ z, ‖f z‖ₑ ∂(weighted σ)

/-- Membership in `L¹(ℍ, σ)`. -/
def MemL1 (f : ℂ → ℂ) (σ : ℂ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict upperHalf) ∧ normL1 f σ < ∞

/-- The quasinorm of `L^{1,∞}(ℍ, σ)`, for functions given by their modulus. -/
noncomputable def normWeak (F : ℂ → ℝ≥0∞) (σ : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ENNReal.ofReal t * weighted σ {z | z ∈ upperHalf ∧ ENNReal.ofReal t < F z}

/-- The positive Bergman operator `P⁺`. -/
noncomputable def posBergman (g : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.pi) * ∫⁻ w in upperHalf, ‖g w‖ₑ * ‖((z - conj w) ^ 2)⁻¹‖ₑ

/-- The Bergman projection `P`. -/
noncomputable def bergman (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(1 / Real.pi : ℝ) * ∫ w in upperHalf, g w * ((z - conj w) ^ 2)⁻¹

/-- The modulus of `v⁻¹ P⁺(f v)`. -/
noncomputable def mixedPos (v : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ‖(v z)⁻¹‖ₑ * posBergman (fun w => f w * v w) z

/-- The modulus of `v⁻¹ P(f v)`. -/
noncomputable def mixedProj (v : ℂ → ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ‖(v z)⁻¹‖ₑ * ‖bergman (fun w => f w * v w) z‖ₑ

/-- The mixed weak-type `(1,1)` estimate for `P⁺` with constant `C`. -/
def MixedBoundPos (u v : ℂ → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ f, MemL1 f (fun z => u z * v z) →
    normWeak (mixedPos v f) (fun z => u z * v z) ≤ C * normL1 f (fun z => u z * v z)

/-- The mixed weak-type `(1,1)` estimate for `P` with constant `C`. -/
def MixedBoundProj (u v : ℂ → ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ f, MemL1 f (fun z => u z * v z) →
    normWeak (mixedProj v f) (fun z => u z * v z) ≤ C * normL1 f (fun z => u z * v z)

/-- The statement that for all `u ∈ B₁` and `v ∈ B_∞` the mixed estimate for `P⁺` holds with some
finite constant, which may depend on `u` and `v` in an arbitrary way. -/
def MixedWeakTypeStatement : Prop :=
  ∀ u v : ℂ → ℝ, IsWeight u → IsWeight v → charB1 u < ∞ → charBinf v < ∞ →
    ∃ C : ℝ≥0∞, C < ∞ ∧ MixedBoundPos u v C

theorem measurableSet_upperHalf : MeasurableSet upperHalf :=
  measurableSet_lt measurable_const Complex.measurable_im

theorem measurableSet_rect {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (A ×ℂ B) :=
  (Complex.measurable_re hA).inter (Complex.measurable_im hB)

theorem volume_rect (A B : Set ℝ) :
    volume (A ×ℂ B) = volume A * volume B := by
  have h : A ×ℂ B = Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B) := by
    ext z; simp [Complex.mem_reProdIm, Complex.measurableEquivRealProd]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

theorem IsInterval.volume_eq {I : Set ℝ} (h : IsInterval I) : volume I = ENNReal.ofReal (len I) :=
  (ENNReal.ofReal_toReal h.2.1.measure_lt_top.ne).symm

theorem IsInterval.len_pos {I : Set ℝ} (h : IsInterval I) : 0 < len I :=
  ENNReal.toReal_pos h.2.2.ne' h.2.1.measure_lt_top.ne

theorem IsInterval.measurableSet_tent {I : Set ℝ} (h : IsInterval I) : MeasurableSet (tent I) :=
  measurableSet_rect h.1.measurableSet measurableSet_Ioc

theorem IsInterval.volume_tent {I : Set ℝ} (h : IsInterval I) :
    volume (tent I) = ENNReal.ofReal (len I ^ 2) := by
  rw [tent, volume_rect, h.volume_eq, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul h.len_pos.le,
    sq]

theorem isInterval_Ico {a b : ℝ} (h : a < b) : IsInterval (Ico a b) :=
  ⟨ordConnected_Ico, Metric.isBounded_Ico a b, by simp [Real.volume_Ico, h]⟩

theorem len_Ico {a b : ℝ} (h : a < b) : len (Ico a b) = b - a := by
  simp [len, Real.volume_Ico, h.le]

theorem tent_subset (I : Set ℝ) : tent I ⊆ upperHalf := fun _ hz => hz.2.1

/-- A function which is not integrable on some tent has infinite `B_∞` characteristic. -/
theorem charBinf_eq_top {σ : ℂ → ℝ} {I : Set ℝ} (hI : IsInterval I)
    (h : ∫⁻ z in tent I, ‖σ z‖ₑ = ∞) : charBinf σ = ∞ :=
  top_unique (le_iSup₂_of_le I hI (by rw [ite_eq_left h]))

/-- A weight which is not integrable on some tent has infinite `B₁` characteristic. -/
theorem charB1_eq_top {σ : ℂ → ℝ} (hσ : IsWeight σ) {I : Set ℝ} (hI : IsInterval I)
    (h : ∫⁻ z in tent I, ‖σ z‖ₑ = ∞) : charB1 σ = ∞ := by
  have hv0 : volume (tent I) ≠ 0 := by
    rw [hI.volume_tent]; exact (ENNReal.ofReal_pos.2 (pow_pos hI.len_pos 2)).ne'
  have hvt : volume (tent I) ≠ ∞ := by rw [hI.volume_tent]; exact ENNReal.ofReal_ne_top
  have hpos : ∀ᵐ z ∂(volume.restrict (tent I)), 0 < σ z :=
    ae_restrict_of_ae_restrict_of_subset (tent_subset I) hσ.2
  have hess : essSup (fun z => ‖(σ z)⁻¹‖ₑ) (volume.restrict (tent I)) ≠ 0 := by
    intro h0
    have hf : ∀ᵐ _z ∂(volume.restrict (tent I)), False := by
      filter_upwards [hpos, ENNReal.ae_le_essSup fun z => ‖(σ z)⁻¹‖ₑ] with z h1 h2
      rw [h0, nonpos_iff_eq_zero, eNorm_eq_zero, inv_eq_zero] at h2
      exact h1.ne' h2
    rw [ae_iff] at hf
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hf
    exact hv0 hf
  refine top_unique (le_iSup₂_of_le I hI ?_)
  rw [avg, h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hvt), ENNReal.top_mul hess]

/-- A measurable positive function which is bounded on every tent is a weight. -/
theorem isWeight_of_bounded {σ : ℂ → ℝ} (hm : Measurable σ) (hp : ∀ z, 0 < σ z)
    (hb : ∀ I, IsInterval I → ∃ M, ∀ z ∈ tent I, σ z ≤ M) : IsWeight σ := by
  refine ⟨fun z hz => ?_, ae_of_all _ hp⟩
  have hz : 0 < z.im := hz
  have hI : IsInterval (Ico (z.re - (z.im + 1)) (z.re + (z.im + 1))) := isInterval_Ico (by linarith)
  obtain ⟨M, hM⟩ := hb _ hI
  refine ⟨tent (Ico (z.re - (z.im + 1)) (z.re + (z.im + 1))),
    mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · have ho : IsOpen (Ioo (z.re - (z.im + 1)) (z.re + (z.im + 1)) ×ℂ Ioo 0 (z.im + 1)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨hz, by linarith⟩⟩) ?_
    rintro w ⟨h1, h2⟩
    have h1 : w.re ∈ Ioo _ _ := h1
    have h2 : w.im ∈ Ioo _ _ := h2
    refine ⟨Ioo_subset_Ico_self h1, h2.1, ?_⟩
    rw [len_Ico (by linarith)]
    have := h2.2
    linarith
  · refine Measure.integrableOn_of_bounded (M := M) ?_ hm.aestronglyMeasurable ?_
    · rw [hI.volume_tent]; exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem hI.measurableSet_tent] with w hw
      rw [Real.norm_of_nonneg (hp w).le]
      exact hM w hw

end BergmanMixedWeak
