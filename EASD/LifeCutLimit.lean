import EASD.LifeCut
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
variable {q D : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n} {M : ℝ} {N L C : ℝ → ℝ}
    (a : TimeTransport T q D u M N L C)
include a in
theorem TimeTransport.estimate
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ R : ℝ, 0 < R → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff R) x‖ ≤ K * R⁻¹)
    {g : ℝ → ℝ} (hg : Continuous g) (hr : ∀ s, C s+(2*L s+K*M)*N s ≤ g s) :
    ∀ t ∈ Icc (0:ℝ) T, (∫ x, ‖q t x‖) ≤ (∫ x, ‖q 0 x‖) + accum g t := by
  have ha {δ : ℝ} (hδ : 0 < δ) :
      ∀ t ∈ Icc (0:ℝ) T, (∫ x, soft δ (q t x)) ≤
        (∫ x, soft δ (q 0 x)) + accum g t := by
    apply accum_limit (fun j t => ∫ x, radialCutoff ((j:ℝ)+1) x * soft δ (q t x))
    · intro j
      have hj : 0 < (j:ℝ)+1 := by positivity
      exact a.cut hδ ((radialCutoff_contDiff _).of_le (by simp))
        (radialCutoff_hasCompactSupport hj) (radial_norm _)
        (fun x => (hk _ hj x).trans (mul_le_of_le_one_right hK
          (inv_le_one_of_one_le₀ (by simp)))) hg hr
    · intro t
      apply PDE.Analysis.tendsto_integral_radialCutoff_mul
      exact (a.mass t).1.norm.mono' ((soft_reg hδ).continuous.comp
        (a.space t).continuous).aestronglyMeasurable (Eventually.of_forall fun _ => soft_le hδ.le _)
  apply accum_limit (fun j t => ∫ x, soft (1/((j:ℝ)+1)) (q t x)) (fun j => ha (by positivity))
  intro t
  apply tendsto_integral_of_dominated_convergence (fun x => ‖q t x‖)
  · intro j
    exact ((soft_reg (by positivity : 0 < 1 / ((j:ℝ)+1))).continuous.comp
      (a.space t).continuous).aestronglyMeasurable
  · exact (a.mass t).1.norm
  · intro j
    exact Eventually.of_forall fun x => soft_le (by positivity) _
  · exact Eventually.of_forall fun x => soft_limit _

end
end EAS.Mild
#print axioms EAS.Mild.TimeTransport.estimate

