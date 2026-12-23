import EASD.MomentWeight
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

def weightedMass (f ρ : Pt n → ℝ) := ∫ x, ρ x * f x

omit [NeZero n] in
theorem ClassicalEuler.weight_increment (c : ClassicalEuler σ Z T)
    {f : Pt n → ℝ} {M : ℝ} (hf : ContDiff ℝ 1 f) (hm : ∀ x, ‖f x‖ ≤ M)
    (hl : ∀ x, ‖fderiv ℝ f x‖ ≤ 1) (j : t ∈ Icc (0:ℝ) T) :
    weightedMass f (c.rho t) ≤ weightedMass f (c.rho 0) +
      ‖massClass Z.1‖ * ‖Z.2.val.1‖ * t := by
  let g := fun s x => fderiv ℝ f x (c.vel s x)
  have hg (s) (a : s ∈ Icc (0:ℝ) T) (x) : ‖g s x‖ ≤ ‖Z.2.val.1‖ :=
    ((fderiv ℝ f x).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hl x)).trans
      (c.speed s a x))
  have he := c.weight_balance (f:=fun _ => f) (D:=fun _ _ => 0) (g:=g)
    (hf.continuous.comp continuous_snd) continuous_const (fun _ _ x => hasDerivAt_const _ (f x))
    (fun s a => ⟨hf,hm,fun _ => zero_add _,hg s a⟩) j
  have hb (s) (a : s ∈ Ioc (0:ℝ) t) :
      ‖∫ x, c.rho s x * g s x‖ ≤ ‖massClass Z.1‖ * ‖Z.2.val.1‖ := by
    have ha : s ∈ Icc (0:ℝ) T := ⟨a.1.le,a.2.trans j.2⟩
    exact (norm_integral_le_integral_norm _).trans (c.weight_bound ha
      ((hf.continuous_fderiv one_ne_zero).clm_apply (c.spaceV s).continuous) (hg s ha)).2
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioc_lt_top hb
  rw [he,Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left j.1] at h
  unfold weightedMass
  linarith [(le_abs_self _).trans h]

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.weight_increment

