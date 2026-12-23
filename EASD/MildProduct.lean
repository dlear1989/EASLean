import EASD.MildSlab
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)


theorem divergence_product_exists (U : VField n m) (S : W^{m,2}(ℝ^n))
    (hm : (n : ℝ) < 2 * m) :
    ∃ Q, DensityDivergenceProduct hm U S Q := by
  choose Q hQ using fun j => exists_scalar_Hm_product hm le_rfl S (divergenceCoefficient hm U j)
  refine ⟨∑ j, Q j,?_⟩
  have hs : baseRepresentative (∑ j, Q j) =ᵐ[volume]
      fun x => ∑ j, baseRepresentative (Q j) x := by
    simpa only [domainMeasure, Measure.restrict_univ] using baseRepresentative_sum_ae Q
  have hall : ∀ᵐ x ∂volume, ∀ j, baseRepresentative (Q j) x =
      baseRepresentative S x * (divergenceCoefficient hm U j).val.1 x :=
    Filter.eventually_all.mpr hQ
  unfold DensityDivergenceProduct
  filter_upwards [hs,hall] with x hsx hx
  rw [hsx,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hx j)

def productCurve (t : ℝ) :=
  (divergence_product_exists (curve hT u t).2 (densityHGraphCLM (curve hT u t).1)
    (orderBound hk)).choose

theorem productCurve_spec (t : ℝ) :
    DensityDivergenceProduct (orderBound hk) (curve hT u t).2
      (densityHGraphCLM (curve hT u t).1) (productCurve hT hk u t) :=
  (divergence_product_exists _ _ _).choose_spec

end
end EAS.Mild
#print axioms EAS.Mild.divergence_product_exists
#print axioms EAS.Mild.productCurve
#print axioms EAS.Mild.productCurve_spec