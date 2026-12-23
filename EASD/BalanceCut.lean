import EASD.MomentumCancel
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

theorem balance_cut {q D F ζ : Pt n → ℝ} {u : Pt n → Pt n} {V K : ℝ}
    (hq : ContDiff ℝ 1 q) (hu : ContDiff ℝ 1 u) (hd : Continuous D)
    (hi : Integrable q) (hf : Integrable F)
    (he : ∀ x, D x = driftR q u x + F x)
    (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hb : ∀ x, ‖ζ x‖ ≤ 1) (hk : ∀ x, ‖fderiv ℝ ζ x‖ ≤ K)
    (hv : ∀ x, ‖u x‖ ≤ V) :
    ‖(∫ x, ζ x * D x) - ∫ x, ζ x * F x‖ ≤ (∫ x, ‖q x‖) * (K*V) := by
  have ha := density_cutoff_mul_integrable hz.continuous hd hc
  have hF : Integrable (fun x => ζ x * F x) := by
    refine hf.norm.mono' (hz.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  rw [← integral_sub ha hF]
  have h (x) : ζ x * D x - ζ x * F x =
      -(ζ x * (fderiv ℝ q x (u x) + PDE.divergence u x * q x)) := by
    rw [he,driftR]
    ring
  simp_rw [h]
  rw [integral_neg,density_cutoff_transport_by_parts hz hq hu hc,neg_neg]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const (K*V)) ?_).trans
    (le_of_eq (integral_mul_const _ _))
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ ζ x).le_opNorm _).trans
    (mul_le_mul (hk x) (hv x) (norm_nonneg _) ((norm_nonneg _).trans (hk x)))) (norm_nonneg _)

end
end EAS.Mild
#print axioms EAS.Mild.balance_cut

