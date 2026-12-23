import EASD.BalanceIntegral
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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

variable (c : ClassicalEuler σ Z T)

omit [NeZero n] in
theorem ClassicalEuler.weight_bound {f : Pt n → ℝ} {M : ℝ} (j : t ∈ Icc (0:ℝ) T)
    (hf : Continuous f) (hm : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun x => c.rho t x * f x) ∧
    (∫ x, ‖c.rho t x * f x‖) ≤ ‖massClass Z.1‖ * M := by
  have hi : Integrable (c.rho t) := (density_L1_representative _ _ (c.density ⟨t,j⟩)).1
  have h (x) : ‖c.rho t x * f x‖ ≤ c.rho t x * M := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (c.sign t j x)]
    exact mul_le_mul_of_nonneg_left (hm x) (c.sign t j x)
  have he := (hi.mul_const M).mono' (hi.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall h)
  refine ⟨he,(integral_mono he.norm (hi.mul_const M) h).trans (le_of_eq ?_)⟩
  rw [integral_mul_const,c.mass t j]

omit [NeZero n] in
theorem weight_drift {r f : Pt n → ℝ} {u : Pt n → Pt n}
    (hr : ContDiff ℝ 1 r) (hf : ContDiff ℝ 1 f) (D : Pt n → ℝ) (x : Pt n) :
    driftR r u x * f x + r x * D x = driftR (fun y => r y * f y) u x +
      r x * (D x + fderiv ℝ f x (u x)) := by
  unfold driftR
  rw [fderiv_fun_mul (hr.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.weight_bound
#print axioms EAS.Mild.weight_drift

