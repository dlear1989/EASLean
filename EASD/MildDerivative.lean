import EASD.MildDuhamelMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



def Kernel.linearPart (u : Path X T) :=
  K.duhamelCLM hT u + (K.duhamelCLM hT).flip u

theorem Kernel.linearPart_apply (u v : Path X T) :
    K.linearPart hT u v = K.duhamel hT u v + K.duhamel hT v u := rfl

omit [CompleteSpace X] in
theorem quadratic_derivative (J : X →L[ℝ] X →L[ℝ] X) (x : X) :
    HasFDerivAt (fun y => y - J y y) (ContinuousLinearMap.id ℝ _ - (J x + J.flip x)) x := by
  have hh := J.hasFDerivAt (x := x)
  exact (hasFDerivAt_id x).sub (hh.clm_apply (hasFDerivAt_id x))

theorem Kernel.residual_derivative (u : Path X T) :
    HasFDerivAt (K.residual hT) (ContinuousLinearMap.id ℝ _ - K.linearPart hT u) u := by
  exact quadratic_derivative (K.duhamelCLM hT) u

theorem Kernel.residual_smooth : ContDiff ℝ (⊤ : ℕ∞) (K.residual hT) :=
  contDiff_id.sub ((K.duhamelCLM hT).contDiff.clm_apply contDiff_id)

def damp (a : ℝ) (u : Path X T) : Path X T :=
  ⟨fun t => Real.exp (a*t.val) • u t,
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous⟩

omit [CompleteSpace X] in
theorem damp_cancel (a : ℝ) (u : Path X T) : damp (-a) (damp a u) = u := by
  ext t
  simp only [damp,ContinuousMap.coe_mk,smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,
    Real.exp_zero,one_smul]

omit [CompleteSpace X] in
theorem damp_sub (a : ℝ) (u v : Path X T) : damp a (u-v) = damp a u - damp a v := by
  ext t
  simp only [damp,ContinuousMap.coe_mk,ContinuousMap.sub_apply,smul_sub]

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.linearPart
#print axioms EAS.Mild.Kernel.linearPart_apply
#print axioms EAS.Mild.Kernel.residual_derivative
#print axioms EAS.Mild.Kernel.residual_smooth
#print axioms EAS.Mild.damp
#print axioms EAS.Mild.damp_cancel
#print axioms EAS.Mild.damp_sub
#print axioms EAS.Mild.quadratic_derivative
