import EASD.MildEvolution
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


omit [NeZero n] in
include hs in
theorem far_continuous {V : ℝ} {ρ : Pt n → ℝ} {b : Pt n → Pt n}
    (hi : Integrable ρ) (hc : Continuous b) (hu : ∀ y, ‖b y‖ ≤ V) :
    Continuous (fun x => ∫ y, kernelForce (smoothFar σ) ρ b x y) := by
  apply continuous_of_dominated (bound := fun y => |ρ y| * (2*V))
  · exact fun x => (far_force_zero hs.le hi hc hu x).1.aestronglyMeasurable
  · intro x
    filter_upwards [] with y
    rw [kernelForce,norm_smul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (smoothFar_bound hs.le _))
      (by linarith only [norm_sub_le (b y) (b x),hu y,hu x]) (norm_nonneg _) (abs_nonneg _)
  · exact hi.abs.mul_const _
  · filter_upwards [] with y
    exact (((far_smooth σ).continuous.comp (continuous_id.sub continuous_const)).mul
      continuous_const).smul (continuous_const.sub hc)

include hs hd in
theorem near_continuous {M V : ℝ} {ρ : Pt n → ℝ} {b : Pt n → Pt n}
    (hr : Continuous ρ) (hρ : ∀ y, |ρ y| ≤ M) (hc : Continuous b) (hu : ∀ y, ‖b y‖ ≤ V) :
    Continuous (fun x => ∫ y, kernelForce (smoothNear σ) ρ b x y) := by
  let G := fun x z : Pt n => (smoothNear σ z * ρ (x-z)) • (b (x-z) - b x)
  have he (x : Pt n) : (∫ y, kernelForce (smoothNear σ) ρ b x y) = ∫ z, G x z := by
    rw [← integral_sub_left_eq_self (kernelForce (smoothNear σ) ρ b x) volume x]
    simp only [kernelForce,sub_sub_cancel,G]
  simp_rw [he]
  apply continuous_of_dominated (bound := fun z => |smoothNear σ z| * M * (2*V))
  · intro x
    exact (((smoothNear_measurable σ).mul (hr.measurable.comp
      (measurable_const.sub measurable_id))).smul
      ((hc.measurable.comp (measurable_const.sub measurable_id)).sub
        measurable_const)).aestronglyMeasurable
  · intro x
    filter_upwards [] with z
    simp only [G,norm_smul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hρ _) (abs_nonneg _))
      (by linarith only [norm_sub_le (b (x-z)) (b x),hu (x-z),hu x])
      (norm_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hρ x)))
  · exact (((smoothNear_integrable hs.le hd).1.abs.mul_const M).mul_const _)
  · filter_upwards [] with z
    exact (continuous_const.mul (hr.comp (continuous_id.sub continuous_const))).smul
      ((hc.comp (continuous_id.sub continuous_const)).sub hc)

end
end EAS.Mild
#print axioms EAS.Mild.far_continuous
#print axioms EAS.Mild.near_continuous

