import EASD.HeatFluxRow
import EASD.DensityFluxHm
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
set_option maxHeartbeats 600000
variable {n k m : ℕ} {t : ℝ}

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def heatFlux (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m)
    (B : X →L[ℝ] Y →L[ℝ] W^{m,p}(ℝ^n; Pt n)) (ht : 0 < t) :=
  post (heatDiv n p ht) (post (fluxRow p a) B)

theorem heatFlux_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m)
    (B : X →L[ℝ] Y →L[ℝ] W^{m,p}(ℝ^n; Pt n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t),
      ‖heatFlux p a B ht‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := heatDiv_norm n p
  let L := post (fluxRow p a) B
  refine ⟨C * ‖L‖, by positivity, ?_⟩
  intro t ht
  rw [mul_right_comm]
  exact (post_norm (heatDiv n p ht) L).trans (mul_le_mul_of_nonneg_right (h ht) (norm_nonneg L))

theorem heatFlux_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m)
    (B : X →L[ℝ] Y →L[ℝ] W^{m,p}(ℝ^n; Pt n)) (ht : 0 < t) (x : X) (y : Y) :
    ⇑(heatFlux p a B ht x y) =ᵐ[volume] fun z =>
      ∑ i : Fin n, PDE.partialDeriv i (gaussianFlow t ((B x y).val a)) z i := by
  have hh := heatDiv_ae n p ht (fluxRow p a (B x y))
  rw [heat_congr ht (fluxRow_ae p a (B x y))] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.heatFlux
#print axioms EAS.Mild.heatFlux_norm
#print axioms EAS.Mild.heatFlux_ae