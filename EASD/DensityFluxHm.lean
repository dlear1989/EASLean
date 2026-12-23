import EASD.HomogeneousVectorProduct
import EASD.DensityFluxW11

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The Hm density component in the scalar PDEAtlas graph convention. -/
def densityHGraphCLM {n m : ℕ} : DensitySpace n m →L[ℝ] W^{m,2}(ℝ^n) :=
  SobolevSpace.VectorValued.scalarEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (densityGraph n m).subtypeL)

@[simp] theorem densityHGraph_base {n m : ℕ} (R : DensitySpace n m) :
    baseRepresentative (densityHGraphCLM R) = (densityBase 2 R.val.1 : Point n → ℝ) := rfl

@[simp] theorem norm_densityHGraph {n m : ℕ} (R : DensitySpace n m) :
    ‖densityHGraphCLM R‖ = ‖R.val.1‖ :=
  SobolevSpace.VectorValued.scalarEquiv.norm_map R.val.1

/-- The actual density flux as a continuous bilinear map into Hm. -/
def densityFluxHmCLM {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    DensitySpace n m →L[ℝ] VelocitySpace n k (Point n) →L[ℝ] W^{m,2}(ℝ^n; Point n) :=
  (vectorHmProductCLM hm hmk).comp densityHGraphCLM

theorem densityFluxHm_base_ae {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) (R : DensitySpace n m)
    (U : VelocitySpace n k (Point n)) :
    ((densityFluxHmCLM hm hmk R U).val (baseIndex n m) : Point n → Point n) =ᵐ[volume]
      fun x => densityBase 2 R.val.1 x • U.val.1 x := by
  change ((vectorHmProductCLM hm hmk (densityHGraphCLM R) U).val (baseIndex n m) :
    Point n → Point n) =ᵐ[volume] _
  exact vectorHmProduct_base_ae hm hmk (densityHGraphCLM R) U

set_option maxHeartbeats 800000 in
/-- A uniform Hm flux bound in the manuscript's actual data spaces.
The velocity norm is LInfinity plus its finite family of top L² derivatives. -/
theorem densityFluxHm_bound {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : DensitySpace n m) (U : VelocitySpace n k (Point n)),
      ‖densityFluxHmCLM hm hmk R U‖ ≤ C * ‖R.val.1‖ * ‖U‖ := by
  obtain ⟨C, hC, hbound⟩ := vectorHmProduct_bound (n := n) (m := m) (k := k) hm hmk
  refine ⟨C, hC, fun R U => ?_⟩
  change ‖vectorHmProductCLM hm hmk (densityHGraphCLM R) U‖ ≤ C * ‖R.val.1‖ * ‖U‖
  simpa only [norm_densityHGraph] using hbound (densityHGraphCLM R) U

set_option maxHeartbeats 800000 in
/-- Difference estimate for the Hm density flux, needed by the local fixed point. -/
theorem densityFluxHm_difference_bound {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R S : DensitySpace n m) (U V : VelocitySpace n k (Point n)),
      ‖densityFluxHmCLM hm hmk R U - densityFluxHmCLM hm hmk S V‖ ≤
        C * (‖R - S‖ * ‖U‖ + ‖S‖ * ‖U - V‖) := by
  obtain ⟨C, hC, hbound⟩ := densityFluxHm_bound (n := n) (m := m) (k := k) hm hmk
  refine ⟨C, hC, fun R S U V => ?_⟩
  let P := densityFluxHmCLM hm hmk
  have hid : P R U - P S V = P (R - S) U + P S (U - V) := by
    simp only [map_sub, sub_apply]
    abel
  change ‖P R U - P S V‖ ≤ C * (‖R - S‖ * ‖U‖ + ‖S‖ * ‖U - V‖)
  calc
    _ = ‖P (R - S) U + P S (U - V)‖ := congrArg norm hid
    _ ≤ ‖P (R - S) U‖ + ‖P S (U - V)‖ := norm_add_le _ _
    _ ≤ C * ‖(R - S).val.1‖ * ‖U‖ + C * ‖S.val.1‖ * ‖U - V‖ :=
      add_le_add (hbound (R - S) U) (hbound S (U - V))
    _ ≤ C * ‖R - S‖ * ‖U‖ + C * ‖S‖ * ‖U - V‖ := by
      gcongr
      · exact norm_fst_le (R - S).val
      · exact norm_fst_le S.val
    _ = _ := by ring

/-- The Hm and W11 constructions represent exactly the same physical flux.
Compatibility of the density graph is used, not an extra equality assumption. -/
theorem densityFlux_Hm_W11_compatible {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) (hk : (n : ℝ) < 2 * ((k : ℝ) - 1))
    (R : DensitySpace n m) (U : VelocitySpace n k (Point n)) :
    ((densityFluxHmCLM hm hmk R U).val (baseIndex n m) : Point n → Point n) =ᵐ[volume]
      ((densityFluxCLM hk R U).val (baseIndex n 1) : Point n → Point n) := by
  have hR := (mem_densityGraph_iff_ae R.val).mp R.property
  simp only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hR
  filter_upwards [densityFluxHm_base_ae hm hmk R U, densityFlux_base_ae hk R U, hR] with x hx hy hρ
  exact hx.trans ((congrArg (fun q => q • U.val.1 x) hρ).trans hy.symm)

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.densityFluxHmCLM
#print axioms EAS.MixedSobolev.densityFluxHm_bound
#print axioms EAS.MixedSobolev.densityFluxHm_difference_bound
#print axioms EAS.MixedSobolev.densityFlux_Hm_W11_compatible
