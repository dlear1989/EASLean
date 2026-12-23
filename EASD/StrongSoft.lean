import EASD.StrongDQIntegral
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

def soft (δ x : ℝ) := Real.sqrt (x^2+δ^2) - δ
def softD (δ x : ℝ) := x / Real.sqrt (x^2+δ^2)
variable {δ : ℝ}

theorem soft_le (hδ : 0 ≤ δ) (x : ℝ) : ‖soft δ x‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs,soft,abs_le]
  have h := Real.le_sqrt_of_sq_le (show δ^2 ≤ x^2+δ^2 by nlinarith)
  have he := Real.sqrt_le_iff.mpr (show 0 ≤ |x|+δ ∧ x^2+δ^2 ≤ (|x|+δ)^2 from
    ⟨by positivity,by nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) hδ]⟩)
  constructor <;> linarith [abs_nonneg x]

theorem softD_le (hδ : 0 < δ) (x : ℝ) : ‖softD δ x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,softD,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt (x^2+δ^2)),
    div_le_iff₀ (by positivity),one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)

theorem soft_deriv (hδ : 0 < δ) (x : ℝ) : HasDerivAt (soft δ) (softD δ x) x := by
  have hh : 0 < x^2+δ^2 := by positivity
  convert (((((hasDerivAt_id' x).pow 2).add_const (δ^2)).sqrt hh.ne').sub_const δ) using 1
  · rfl
  · simp [softD]
    ring

theorem soft_reg (hδ : 0 < δ) : ContDiff ℝ 1 (soft δ) := by
  have hh (x : ℝ) : x^2+δ^2 ≠ 0 := by positivity
  exact (((contDiff_id.pow 2).add contDiff_const).sqrt hh).sub contDiff_const

theorem softD_cont (hδ : 0 < δ) : Continuous (softD δ) :=
  continuous_id.div (((continuous_id.pow 2).add continuous_const).sqrt)
    (fun x => by change Real.sqrt (x^2+δ^2) ≠ 0; positivity)

theorem soft_limit (x : ℝ) : Tendsto (fun j : ℕ => soft (1/((j:ℝ)+1)) x) atTop (𝓝 |x|) := by
  have hc : Continuous (fun d => soft d x) := by unfold soft; fun_prop
  simpa only [Function.comp_def,soft,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    Real.sqrt_sq_eq_abs,sub_zero] using
    (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

end
end EAS.Mild
#print axioms EAS.Mild.soft_le
#print axioms EAS.Mild.softD_le
#print axioms EAS.Mild.soft_deriv
#print axioms EAS.Mild.soft_reg
#print axioms EAS.Mild.softD_cont
#print axioms EAS.Mild.soft_limit

