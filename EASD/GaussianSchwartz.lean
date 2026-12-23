import PDE.DistributionTheory.Schwartz.PartialDerivative
import PDE.Parabolic.Heat.Kernel.Schwartz
import EASD.SchwartzState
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

def doublePoint (n : ℕ) : Pt n ≃L[ℝ] Pt n where
  toFun x := (2:ℝ) • x
  invFun x := (2:ℝ)⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv x := inv_smul_smul₀ (by norm_num) x
  right_inv x := smul_inv_smul₀ (by norm_num) x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

open HeatEquation

def bell (n : ℕ) : 𝓢(Pt n,ℝ) :=
  (heatKernelConstant n)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (doublePoint n) (heatKernelSchwartz n)

theorem bell_apply (x : Pt n) : bell n x = Real.exp (-‖x‖^2) := by
  change (heatKernelConstant n)⁻¹ * heatKernelSchwartz n ((2:ℝ) • x) = _
  rw [heatKernelSchwartz_apply,fundamentalSolutionHeat_one_eq,heatQuadratic_apply,
    inv_mul_cancel_left₀ (heatKernelConstant_pos n).ne',norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

def bellVector (A : Pt n →L[ℝ] Pt n) : 𝓢(Pt n,Pt n) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) A.hasTemperateGrowth (bell n)

theorem bellVector_apply (A : Pt n →L[ℝ] Pt n) (x : Pt n) :
    bellVector A x = Real.exp (-‖x‖^2) • A x := by
  rw [← bell_apply]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.bell_apply
#print axioms EAS.Mild.bellVector_apply

