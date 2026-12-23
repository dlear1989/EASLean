import EASD.HeatPairBound
import EASD.HeatFluxGraph
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
variable {n k m : ℕ} {t : ℝ}


theorem post_heat_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : X →L[ℝ] Y →L[ℝ] W^{m,p}(ℝ^n; Pt n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖post (sobolevDivHeat n m p ht) B x y‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖x‖ * ‖y‖ := by
  obtain ⟨A,hA,ha⟩ := sobolevDivHeat_norm n m p
  obtain ⟨D,hD,hd⟩ := bilinear_constant B
  refine ⟨A * D, mul_nonneg hA hD, ?_⟩
  intro t ht x y
  apply ((sobolevDivHeat n m p ht).le_opNorm (B x y)).trans
  apply (mul_le_mul (ha ht) (hd x y) (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem propagatedHm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖propagatedHm hk ht R U‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖R‖ * ‖U‖ :=
  @post_heat_bound n k (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k))
    _ _ 2 _ (densityFluxHmCLM hk (Nat.le_succ k))

include hk in
theorem propagatedW11_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖propagatedW11 hk ht R U‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖R‖ * ‖U‖ :=
  @post_heat_bound n 1 (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k))
    _ _ 1 _ (densityFluxCLM (velocityExponent hk))

include hk in
theorem densityDivHeat_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖densityDivHeat hk ht R U‖ ≤ C * t ^ (-(1/2 : ℝ)) * ‖R‖ * ‖U‖ :=
  @paired_bound (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; ℝ)) (W^{1,1}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _ (densityGraph n k)
    (fun ht => propagatedHm hk ht) (fun ht => propagatedW11 hk ht)
    (fun ht => propagated_mem hk ht) (propagatedHm_bound hk) (propagatedW11_bound hk)

end
end EAS.Mild
#print axioms EAS.Mild.post_heat_bound
#print axioms EAS.Mild.propagatedHm_bound
#print axioms EAS.Mild.propagatedW11_bound
#print axioms EAS.Mild.densityDivHeat_bound