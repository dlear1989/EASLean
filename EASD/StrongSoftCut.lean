import EASD.StrongSoftBalance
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

theorem soft_cut {δ : ℝ} (hδ : 0 < δ) {q D G ζ : Pt n → ℝ} {u : Pt n → Pt n}
    (hq : ContDiff ℝ 1 q) (hu : ContDiff ℝ 1 u) (hd : Continuous D)
    (hz : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hi : Integrable q) (hg : Integrable G)
    {L M K : ℝ} (hl : ∀ x, ‖PDE.divergence u x‖ ≤ L)
    (hm : ∀ x, ‖u x‖ ≤ M) (hk : ∀ x, ‖fderiv ℝ ζ x‖ ≤ K)
    (hz1 : ∀ x, ‖ζ x‖ ≤ 1) (he : ∀ x, ‖D x - driftR q u x‖ ≤ G x) :
    ‖∫ x, ζ x * (softD δ (q x) * D x)‖ ≤
      (∫ x, G x) + (2*L + K*M) * ∫ x, ‖q x‖ := by
  let f := soft δ ∘ q
  let F := fun x => softD δ (q x) * D x
  let H := fun x => fderiv ℝ f x (u x) + PDE.divergence u x * f x
  have hf : ContDiff ℝ 1 f := (soft_reg hδ).comp hq
  have hF : Continuous F := ((softD_cont hδ).comp hq.continuous).mul hd
  have hdiv : Continuous (PDE.divergence u) := by
    apply continuous_finsetSum
    intro j _
    exact ((EuclideanSpace.proj j).contDiff.comp hu).continuous_partialDeriv j
  have hH : Continuous H :=
    (((hf.fderiv_right (m:=0) (by norm_num)).continuous).clm_apply hu.continuous).add
      (hdiv.mul hf.continuous)
  have h1 : ‖∫ x, ζ x * (F x + H x)‖ ≤ (∫ x, G x) + 2*L * ∫ x, ‖q x‖ := by
    rw [← integral_const_mul,← integral_add hg (hi.norm.const_mul (2*L))]
    apply norm_integral_le_of_norm_le (hg.add (hi.norm.const_mul (2*L)))
    filter_upwards [] with x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz1 x)).trans
      (soft_balance hδ hq u x _ _ _ (he x) (hl x))
  have h2 : ‖∫ x, f x * fderiv ℝ ζ x (u x)‖ ≤ K*M * ∫ x, ‖q x‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.norm.const_mul (K*M))
    filter_upwards [] with x
    rw [norm_mul,mul_comm]
    exact mul_le_mul (((fderiv ℝ ζ x).le_opNorm _).trans
      (mul_le_mul (hk x) (hm x) (norm_nonneg _) ((norm_nonneg _).trans (hk x))))
      (soft_le hδ.le _) (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hk x))
        ((norm_nonneg _).trans (hm x)))
  have hb : (∫ x, ζ x * H x) = -(∫ x, f x * fderiv ℝ ζ x (u x)) :=
    density_cutoff_transport_by_parts hz hf hu hc
  simp_rw [mul_add] at h1
  rw [integral_add (density_cutoff_mul_integrable hz.continuous hF hc)
    (density_cutoff_mul_integrable hz.continuous hH hc),hb,← sub_eq_add_neg] at h1
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

end
end EAS.Mild
#print axioms EAS.Mild.soft_cut

