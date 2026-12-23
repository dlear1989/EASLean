import EASD.MildAllOrders
import PDE.Parabolic.Heat.ConvolutionSpace.Equation
import PDE.Parabolic.Heat.ConvolutionTime
import PDE.Parabolic.Heat.WholeSpace.GaussianFlowDerivative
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

open HeatEquation
theorem heat_initial_eq (g : Pt n → ℝ) (x : Pt n) (t : ℝ) :
    gaussianFlow t g x = initialValueSolution g x t := by
  by_cases ht : 0 < t
  · simp only [gaussianFlow,ite_eq_left ht,initialValueSolution,ite_eq_right ht.not_ge,
      convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun y => fundamentalSolutionHeat y t * g (x-y)) volume x]
    simp only [sub_sub_cancel]
  · simp [gaussianFlow,initialValueSolution,ht,le_of_not_gt ht]

theorem heat_trace_deriv (g : Pt n → ℝ) (hg : Continuous g) (hb : ∃ M, ∀ y, |g y| ≤ M)
    (x : Pt n) (ht : 0 < t) :
    HasDerivAt (fun s => gaussianFlow s g x) (PDE.laplacian (gaussianFlow t g) x) t := by
  have he (s : ℝ) : gaussianFlow s g = fun y => initialValueSolution g y s :=
    funext fun y => heat_initial_eq g y s
  simp_rw [he]
  rw [← deriv_initialValueSolution_time_eq_laplacian g x t ht hg hb]
  exact (hasDerivAt_initialValueSolution_time g x t ht hg hb).differentiableAt.hasDerivAt

end
end EAS.Mild
#print axioms EAS.Mild.heat_initial_eq
#print axioms EAS.Mild.heat_trace_deriv