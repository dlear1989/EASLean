import EAS.HalfSpaceKernelSource

namespace EAS.ReflectedIntegration

open MeasureTheory Set

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Coordinate reflection as a genuine linear isometric equivalence. -/
noncomputable def reflection (j : Fin n) : E ≃ₗᵢ[ℝ] E where
  toFun := EAS.reflectCoord j
  invFun := EAS.reflectCoord j
  left_inv := EAS.reflectCoord_twice j
  right_inv := EAS.reflectCoord_twice j
  map_add' x y := by
    ext i
    by_cases h : i = j <;> simp [h, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    by_cases h : i = j <;> simp [h]
  norm_map' x := by
    change ‖EAS.reflectCoord j x‖ = ‖x‖
    have hzero : EAS.reflectCoord j (0 : E) = 0 := by ext i; simp
    simpa only [hzero, dist_zero_right] using (EAS.reflectCoord_isometry j).dist_eq x 0

theorem reflection_measurePreserving (j : Fin n) :
    MeasurePreserving (EAS.reflectCoord j) (volume : Measure E) volume :=
  (reflection j).measurePreserving

/-- The boundary of a coordinate halfspace has zero Lebesgue measure. -/
theorem coordinate_plane_null (j : Fin n) :
    volume {y : E | y j = 0} = 0 := by
  let p := (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro h
    have hmem : (EuclideanSpace.single j (1 : ℝ) : E) ∈ LinearMap.ker p := by
      rw [h]
      trivial
    have hz : (EuclideanSpace.single j (1 : ℝ) : E) j = 0 := hmem
    simpa using hz
  exact Measure.addHaar_submodule volume (LinearMap.ker p) hp

theorem positive_measurable (j : Fin n) : MeasurableSet {y : E | 0 < y j} :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurableSet

theorem negative_measurable (j : Fin n) : MeasurableSet {y : E | y j < 0} :=
  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const).measurableSet

/-- Whole-space integration split into the positive halfspace and the
reflection of its negative counterpart. The boundary is discarded only
after proving that it is null. -/
theorem integral_pair (j : Fin n) {f : E → ℝ} (hf : Integrable f) :
    (∫ y, f y) = (∫ y in {y : E | 0 < y j}, f y) +
      (∫ y in {y : E | 0 < y j}, f (EAS.reflectCoord j y)) := by
  have hne : ∀ᵐ y ∂(volume : Measure E), y j ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using coordinate_plane_null j
  have hsets : {y : E | 0 < y j}ᶜ =ᵐ[volume] {y : E | y j < 0} := by
    filter_upwards [hne] with y hy
    simp only [mem_compl_iff, mem_setOf_eq]
    apply propext
    constructor
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h) hy
    · intro h
      exact not_lt_of_ge h.le
  have hpre : (EAS.reflectCoord j) ⁻¹' {y : E | y j < 0} = {y : E | 0 < y j} := by
    ext y
    simp [EAS.reflectCoord_apply]
  have hchange := (reflection_measurePreserving j).setIntegral_preimage_emb
    (reflection j).toHomeomorph.measurableEmbedding f {y : E | y j < 0}
  rw [hpre] at hchange
  rw [← integral_add_compl (positive_measurable j) hf, setIntegral_congr_set hsets, hchange]

end EAS.ReflectedIntegration

#print axioms EAS.ReflectedIntegration.reflection_measurePreserving
#print axioms EAS.ReflectedIntegration.coordinate_plane_null
#print axioms EAS.ReflectedIntegration.integral_pair
