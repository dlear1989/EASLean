import EASD.AlignmentLift

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def injectAxis (j : Fin n) : ℝ →L[ℝ] Point n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)

omit [NeZero n] in
theorem injectAxis_norm (j : Fin n) : ‖injectAxis j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro r
  change ‖r • (EuclideanSpace.single j (1:ℝ))‖ ≤ _
  simp [norm_smul]

def assembleAxes (S : Fin n → VelocitySpace n k ℝ) : VelocitySpace n k (Point n) :=
  ∑ j : Fin n, mapHomogeneous (injectAxis j) (S j)

omit [NeZero n] in
theorem assembleAxes_base (f : Lp (Point n) ∞ (volume : Measure (Point n)))
    (S : Fin n → VelocitySpace n k ℝ)
    (h : ∀ j, (S j).val.1 = (EuclideanSpace.proj j : Point n →L[ℝ] ℝ).compLp f) :
    (assembleAxes S).val.1 = f := by
  let L : VelocitySpace n k (Point n) →L[ℝ] Lp (Point n) ∞ (volume : Measure (Point n)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (graph n k (Point n)).subtypeL
  change L (assembleAxes S) = f
  rw [assembleAxes, map_sum]
  have hae : ∀ᵐ x ∂volume, ∀ j : Fin n,
      L (mapHomogeneous (injectAxis j) (S j)) x = injectAxis j (f x j) := by
    apply ae_all_iff.mpr
    intro j
    change ((injectAxis j).compLp (S j).val.1 : Point n → Point n) =ᵐ[volume] _
    rw [h j]
    let P := (EuclideanSpace.proj j : Point n →L[ℝ] ℝ)
    filter_upwards [(injectAxis j).coeFn_compLp (P.compLp f), P.coeFn_compLp f] with x hx hy
    exact hx.trans (congrArg (injectAxis j) hy)
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => L (mapHomogeneous (injectAxis j) (S j))), hae] with x hx h1
  rw [hx, Finset.sum_apply]
  simp_rw [h1]
  ext i
  simp [injectAxis, Pi.single_apply]

omit [NeZero n] in
theorem assembleAxes_top (S : Fin n → VelocitySpace n k ℝ) (a : Fin k → Fin n) :
    ‖(assembleAxes S).val.2 a‖ ≤ ∑ j, ‖(S j).val.2 a‖ := by
  let L : VelocitySpace n k (Point n) →L[ℝ] Lp (Point n) 2 (volume : Measure (Point n)) :=
    (ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (graph n k (Point n)).subtypeL)
  change ‖L (assembleAxes S)‖ ≤ _
  rw [assembleAxes, map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (mapHomogeneous_top_norm (injectAxis j) (S j) a).trans
  exact mul_le_of_le_one_left (norm_nonneg _) (injectAxis_norm j)

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.injectAxis_norm
#print axioms EAS.HomogeneousInterpolation.assembleAxes_base
#print axioms EAS.HomogeneousInterpolation.assembleAxes_top
