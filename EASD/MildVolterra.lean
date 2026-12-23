import EASD.MildTriangle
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
open scoped Convolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


theorem volterra_deriv {f g : ℝ → ℝ → X} {v : ℝ → X}
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) (hv : Continuous v)
    (he : ∀ s r, s ≤ r → f r s = v s + ∫ a in s..r, g a s) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, f r s) (v t + ∫ s in (0:ℝ)..t, g t s) t := by
  have hc : Continuous (fun r => ∫ s in (0:ℝ)..r, g r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_id
  apply derivative_of_integrated (hv.add hc) _ ht
  intro r hr
  simp only [intervalIntegral.integral_same,zero_add,Pi.add_apply]
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← triangle_swap hg hr]
  have hi : IntervalIntegrable (fun s => ∫ a in s..r, g a s) volume 0 r := by
    have hh : Continuous (f r) := hf.comp (continuous_const.prodMk continuous_id)
    apply ((hh.sub hv).intervalIntegrable 0 r).congr
    intro s hs
    rw [uIoc_of_le hr] at hs
    simp [he s r hs.2]
  rw [← intervalIntegral.integral_add (hv.intervalIntegrable _ _) hi]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr] at hs
  exact he s r hs.2

end
end EAS.Mild
#print axioms EAS.Mild.volterra_deriv