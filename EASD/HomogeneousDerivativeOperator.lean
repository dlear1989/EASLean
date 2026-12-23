import EASD.HomogeneousInterpolationEndpoints

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Every weak derivative through order k is bounded by the complete homogeneous
graph norm in its sharp interpolation exponent. -/
theorem exists_bounded_homogeneous_derivative {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k)
    (α : List (Fin n)) (hα : α.length ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : EAS.MixedSobolev.VelocitySpace n k ℝ,
      ∃ D : Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)),
        HasWeakDerivativeOn Set.univ α U.val.1 D ∧ ‖D‖ ≤ C * ‖U‖ := by
  obtain ⟨C, hC, hGN⟩ := homogeneous_GN_all_orders (n := n) hk
  refine ⟨C, hC, fun U => ?_⟩
  obtain ⟨d, hd, _⟩ := EAS.MixedSobolev.homogeneous_intermediate_derivatives_local U
  let a := derivIndexOfList α hα
  have hw : HasWeakDerivativeOn Set.univ α U.val.1 (d a) :=
    (hd a).perm (derivIndexOfList_toList_perm α hα)
  obtain ⟨hm, hb⟩ := hGN U ‖U.val.2‖ (norm_nonneg _) (fun b => norm_le_pi_norm U.val.2 b)
    α hα (d a) hw
  let D : Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)) := hm.toLp (d a)
  have he : (D : Point n → ℝ) =ᵐ[volume] d a := hm.coeFn_toLp
  refine ⟨D, hw.congr_ae Filter.EventuallyEq.rfl ?_, ?_⟩
  · simpa only [domainMeasure, Measure.restrict_univ] using he.symm
  have hn : ‖D‖ = lpNorm (d a) (derivativeExponent k α.length) volume := by
    change (eLpNorm D _ volume).toReal = (eLpNorm (d a) _ volume).toReal
    rw [eLpNorm_congr_ae he]
  rw [hn]
  have hbU : ‖U.val.1‖ ≤ ‖U‖ := le_max_left _ _
  have htU : ‖U.val.2‖ ≤ ‖U‖ := le_max_right _ _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hθ : 0 ≤ (α.length : ℝ) / k := div_nonneg (Nat.cast_nonneg _) hkR.le
  have hθ1 : 0 ≤ 1 - (α.length : ℝ) / k := by
    have hi := (div_le_one hkR).mpr (show (α.length : ℝ) ≤ k by exact_mod_cast hα)
    linarith
  apply hb.trans
  calc
    _ ≤ C * ‖U‖ ^ (1 - (α.length : ℝ) / k) * ‖U‖ ^ ((α.length : ℝ) / k) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add' (norm_nonneg U) (by ring_nf; norm_num),
        sub_add_cancel, Real.rpow_one]

/-- The actual weak derivative is a continuous linear map out of the mixed
homogeneous graph. This prepares strong convergence of all derivative rows
under the already verified initial-data mollification. -/
theorem exists_homogeneous_derivative_CLM {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k)
    (α : List (Fin n)) (hα : α.length ≤ k)
    [Fact (1 ≤ derivativeExponent k α.length)] :
    ∃ D : EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
        Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)),
      ∀ U, HasWeakDerivativeOn Set.univ α U.val.1 (D U) := by
  obtain ⟨C, _, hD⟩ := exists_bounded_homogeneous_derivative (n := n) hk α hα
  choose Q hQw hQn using hD
  let L : EAS.MixedSobolev.VelocitySpace n k ℝ →ₗ[ℝ]
      Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)) := {
    toFun := Q
    map_add' := by
      intro U V
      have hb : (fun x => U.val.1 x + V.val.1 x) =ᵐ[domainMeasure n Set.univ]
          ((U + V).val.1 : Point n → ℝ) := by
        have he := Lp.coeFn_add U.val.1 V.val.1
        simp only [domainMeasure, Measure.restrict_univ]
        filter_upwards [he] with x hx
        exact hx.symm
      have ht : (fun x => Q U x + Q V x) =ᵐ[domainMeasure n Set.univ]
          ((Q U + Q V : Lp ℝ (derivativeExponent k α.length) volume) : Point n → ℝ) := by
        simp only [domainMeasure, Measure.restrict_univ]
        filter_upwards [Lp.coeFn_add (Q U) (Q V)] with x hx
        exact hx.symm
      have hw := (hasWeakDerivativeOn_add (hQw U) (hQw V)).congr_ae hb ht
      apply Lp.ext
      simpa only [domainMeasure, Measure.restrict_univ] using
        (hQw (U + V)).unique_ae isOpen_univ hw
    map_smul' := by
      intro c U
      have hb : (c • (U.val.1 : Point n → ℝ)) =ᵐ[domainMeasure n Set.univ]
          ((c • U).val.1 : Point n → ℝ) := by
        simp only [domainMeasure, Measure.restrict_univ]
        filter_upwards [Lp.coeFn_smul c U.val.1] with x hx
        exact hx.symm
      have ht : (c • (Q U : Point n → ℝ)) =ᵐ[domainMeasure n Set.univ]
          ((c • Q U : Lp ℝ (derivativeExponent k α.length) volume) : Point n → ℝ) := by
        simp only [domainMeasure, Measure.restrict_univ]
        filter_upwards [Lp.coeFn_smul c (Q U)] with x hx
        exact hx.symm
      have hw := (hasWeakDerivativeOn_smul c (hQw U)).congr_ae hb ht
      apply Lp.ext
      simpa only [domainMeasure, Measure.restrict_univ, RingHom.id_apply] using
        (hQw (c • U)).unique_ae isOpen_univ hw }
  exact ⟨L.mkContinuous C hQn, fun U => hQw U⟩

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.exists_bounded_homogeneous_derivative
#print axioms EAS.HomogeneousInterpolation.exists_homogeneous_derivative_CLM
