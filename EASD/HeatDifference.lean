import EASD.HeatDensityBase
import EASD.HeatForce
import EASD.MildForceOperator
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
variable {n k m : ℕ} {t : ℝ}

theorem bilinear_difference {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z)
    {C : ℝ} (h : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x x' : X) (y y' : Y) :
    ‖B x y - B x' y'‖ ≤ C * (‖x-x'‖ * ‖y‖ + ‖x'‖ * ‖y-y'‖) := by
  have he : B x y - B x' y' = B (x-x') y + B x' (y-y') := by
    rw [map_sub, sub_apply, map_sub]
    abel
  rw [he, mul_add, ← mul_assoc, ← mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))

variable [NeZero n] {σ : ℝ} (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
  (hs : 0 < σ) (hd : σ < n)

theorem heatForce_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R S : DensitySpace n k) (U V : VField n k),
      ‖heatForce hk0 hk hs hd ht R U - heatForce hk0 hk hs hd ht S V‖ ≤
        C * (‖R-S‖ * ‖U‖ + ‖S‖ * ‖U-V‖) := by
  obtain ⟨C,hC,h⟩ := heatForce_bound hk0 hk hs hd
  refine ⟨C,hC,?_⟩
  intro t ht
  exact @bilinear_difference (DensitySpace n k) (VField n k) (Ambient n (k+1) (Pt n))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _
    (heatForce hk0 hk hs hd ht) C (h ht)

theorem heatHm_difference (a : DerivIndex n k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R S : DensitySpace n k) (U V : VField n k),
      ‖heatHm hk a ht R U - heatHm hk a ht S V‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * (‖R-S‖ * ‖U‖ + ‖S‖ * ‖U-V‖) := by
  obtain ⟨C,hC,h⟩ := heatHm_bound hk a
  refine ⟨C,hC,?_⟩
  intro t ht
  exact @bilinear_difference (DensitySpace n k) (VField n k) (HeatLp n 2 ℝ)
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _
    (heatHm hk a ht) _ (h ht)

theorem heatW11_difference (a : DerivIndex n 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R S : DensitySpace n k) (U V : VField n k),
      ‖heatW11 hk a ht R U - heatW11 hk a ht S V‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * (‖R-S‖ * ‖U‖ + ‖S‖ * ‖U-V‖) := by
  obtain ⟨C,hC,h⟩ := heatW11_bound hk a
  refine ⟨C,hC,?_⟩
  intro t ht
  exact @bilinear_difference (DensitySpace n k) (VField n k) (HeatLp n 1 ℝ)
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _
    (heatW11 hk a ht) _ (h ht)

end
end EAS.Mild
#print axioms EAS.Mild.bilinear_difference
#print axioms EAS.Mild.heatForce_difference
#print axioms EAS.Mild.heatHm_difference
#print axioms EAS.Mild.heatW11_difference