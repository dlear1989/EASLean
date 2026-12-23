import PDE.DistributionTheory.Schwartz.PartialDerivative
import PDE.Parabolic.Heat.Kernel.Schwartz
import EASD.GaussianSchwartz
import EASD.MildDerivativePath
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

open scoped NNReal
variable {T : ℝ}

open scoped SchwartzMap

theorem gaussian_state (m : ℕ) {b : ℝ} (hb : 0 ≤ b) (A : Pt n →L[ℝ] Pt n) :
    ∃ Z : StateSpace n (m+1),
      InitialFields Z (fun x => b * Real.exp (-‖x‖^2))
        (fun x => Real.exp (-‖x‖^2) • A x) := by
  let r : 𝓢(Pt n,ℝ) := b • bell n
  have he : ⇑r = fun x => b * Real.exp (-‖x‖^2) := by
    funext x
    change b * bell n x = _
    rw [bell_apply]
  have hv : ⇑(bellVector A) = fun x => Real.exp (-‖x‖^2) • A x := funext (bellVector_apply A)
  rw [← he,← hv]
  exact schwartz_initial r (bellVector A)
    (fun x => by rw [he]; exact mul_nonneg hb (Real.exp_pos _).le) m

end
end EAS.Mild
#print axioms EAS.Mild.gaussian_state

