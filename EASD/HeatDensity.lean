import EASD.HeatFlux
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
set_option maxHeartbeats 500000
variable {n k m : ℕ} {t : ℝ}

theorem heatFlux_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m)
    (B : X →L[ℝ] Y →L[ℝ] W^{m,p}(ℝ^n; Pt n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (x : X) (y : Y),
      ‖heatFlux p a B ht x y‖ ≤ C * t ^ (-(1 / 2 : ℝ)) * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,h⟩ := heatFlux_norm p a B
  refine ⟨C,hC,?_⟩
  intro t ht x y
  exact ((heatFlux p a B ht).le_opNorm₂ x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h ht) (norm_nonneg x)) (norm_nonneg y))

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def heatHm (hk : (n : ℝ) < 2 * k) (a : DerivIndex n k) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] HeatLp n 2 ℝ :=
  @heatFlux n k t (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _
    2 _ a (densityFluxHmCLM (k := k+1) hk (Nat.le_succ k)) ht

include hk in
theorem heatHm_bound (a : DerivIndex n k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖heatHm hk a ht R U‖ ≤ C * t ^ (-(1 / 2 : ℝ)) * ‖R‖ * ‖U‖ :=
  @heatFlux_bound n k (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _
    2 _ a (densityFluxHmCLM (k := k+1) hk (Nat.le_succ k))

def heatW11 (hk : (n : ℝ) < 2 * k) (a : DerivIndex n 1) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] HeatLp n 1 ℝ :=
  @heatFlux n 1 t (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _
    1 _ a (densityFluxCLM (m := k) (k := k+1) (by push_cast; linarith only [hk] : (n : ℝ) < 2 * (((k+1 : ℕ) : ℝ) - 1))) ht

include hk in
theorem heatW11_bound (a : DerivIndex n 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t) (R : DensitySpace n k) (U : VField n k),
      ‖heatW11 hk a ht R U‖ ≤ C * t ^ (-(1 / 2 : ℝ)) * ‖R‖ * ‖U‖ :=
  @heatFlux_bound n 1 (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k)) _ _
    1 _ a (densityFluxCLM (m := k) (k := k+1) (by push_cast; linarith only [hk] : (n : ℝ) < 2 * (((k+1 : ℕ) : ℝ) - 1)))

end
end EAS.Mild
#print axioms EAS.Mild.heatFlux_bound
#print axioms EAS.Mild.heatHm
#print axioms EAS.Mild.heatHm_bound
#print axioms EAS.Mild.heatW11
#print axioms EAS.Mild.heatW11_bound