import EASD.StrongAssembly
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


open SobolevSpace.VectorValued
variable (μ : Mollifier n) {ε : ℝ} (he : 0 < ε)

def reverseKernel (μ : Mollifier n) (ε : ℝ) (x : Pt n) := scaled μ ε (-x)

include he in
theorem reverse_compact : HasCompactSupport (reverseKernel μ ε) :=
  (scaled_hasCompactSupport μ he).comp_homeomorph (Homeomorph.neg _)

theorem reverse_local : LocallyIntegrable (reverseKernel μ ε) volume :=
  ((scaled_contDiff μ (ε:=ε)).continuous.comp continuous_neg).locallyIntegrable

def adjTest (μ : Mollifier n) {ε : ℝ} (he : 0 < ε) (φ : Test n) : Test n :=
  ⟨φ.toFun ⋆ reverseKernel μ ε,
    φ.hasCompactSupport.contDiff_convolution_left _ φ.contDiff (reverse_local μ),
    φ.hasCompactSupport.convolution _ (reverse_compact μ he), by simp⟩

theorem adjTest_deriv (φ : Test n) (α : List (Fin n)) :
    iteratedPartialDerivTest α (adjTest μ he φ) = adjTest μ he (iteratedPartialDerivTest α φ) := by
  ext x
  exact congrFun (iteratedPartialDeriv_convolution_left φ.contDiff φ.hasCompactSupport
    (reverse_local μ (ε:=ε)) α) x

theorem adjTest_apply (φ : Test n) (x : Pt n) :
    adjTest μ he φ x = ∫ y, scaled μ ε y * φ (x+y) := by
  change (φ.toFun ⋆ reverseKernel μ ε) x = _
  rw [convolution_lsmul_swap,← integral_neg_eq_self]
  simp [reverseKernel,smul_eq_mul,mul_comm]

theorem adjTest_pair (φ : Test n) (u : HeatLp n 2 ℝ) :
    (∫ x, φ x • (scaled μ ε ⋆ (u : Pt n → ℝ)) x) =
    ∫ x, adjTest μ he φ x • u x := by
  have hk := integrable_scaled μ he
  rw [kernel_test hk φ (Lp.memLp u)]
  have hi := (measurePreserving_add_prod (volume : Measure (Pt n)) volume).integrable_comp_of_integrable
    (kernel_test_integrable hk φ (Lp.memLp u))
  simp only [Function.comp_def,add_sub_cancel_right,smul_eq_mul] at hi
  simp_rw [← integral_smul]
  refine (integral_integral_swap (f:=fun y x => scaled μ ε y • φ (x+y) • u x) hi.swap).trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [adjTest_apply,smul_eq_mul,← mul_assoc,integral_mul_const]

end
end EAS.Mild
#print axioms EAS.Mild.reverse_compact
#print axioms EAS.Mild.reverse_local
#print axioms EAS.Mild.adjTest_deriv
#print axioms EAS.Mild.adjTest_apply
#print axioms EAS.Mild.adjTest_pair

