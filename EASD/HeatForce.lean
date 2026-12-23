import EASD.HeatVelocity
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
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

theorem bilinear_constant {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  ⟨‖B‖, B.opNorm_nonneg, B.le_opNorm₂⟩

theorem heatVelocity_bilinear_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y →L[ℝ] VField n k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖heatVelocity n k ht (B x y)‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨A,hA,h⟩ := heatVelocityRows_norm n (k+1)
  obtain ⟨D,hD,hb⟩ := bilinear_constant B
  refine ⟨A * D, by positivity, ?_⟩
  intro t ht x y
  calc
    _ ≤ A * ‖B x y‖ := ((heatVelocityRows n (k+1) ht).le_opNorm (B x y).val).trans
      (mul_le_mul_of_nonneg_right (h ht) (norm_nonneg _))
    _ ≤ A * (D * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hb x y) hA
    _ = _ := by ring

variable [NeZero n] {σ : ℝ} (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
  (hs : 0 < σ) (hd : σ < n)

def heatForce (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] Ambient n (k+1) (Pt n) :=
  @post (DensitySpace n k) (VField n k) (VField n k) (Ambient n (k+1) (Pt n))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (heatVelocity n k ht) (forceCLM hk0 hk hs hd)

theorem heatForce_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖heatForce hk0 hk hs hd ht R U‖ ≤ C * ‖R‖ * ‖U‖ :=
  @heatVelocity_bilinear_bound n k (DensitySpace n k) (VField n k)
    _ (Submodule.normedSpace (densityGraph n k)) _ _ (forceCLM hk0 hk hs hd)

theorem heatForce_ae (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(heatForce hk0 hk hs hd ht R U).1 =ᵐ[volume]
      gaussianFlow t (physicalAlignment σ (massClass R) U.val.1) := by
  rw [← heat_congr ht (forceCLM_ae hk0 hk hs hd R U)]
  exact heat_ae n ∞ (Pt n) ht (forceCLM hk0 hk hs hd R U).val.1

end
end EAS.Mild
#print axioms EAS.Mild.bilinear_constant
#print axioms EAS.Mild.heatVelocity_bilinear_bound
#print axioms EAS.Mild.heatForce
#print axioms EAS.Mild.heatForce_bound
#print axioms EAS.Mild.heatForce_ae