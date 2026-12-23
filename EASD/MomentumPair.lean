import EASD.HighTheorem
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

variable {ρ : Pt n → ℝ} {u : Pt n → Pt n} {M V : ℝ}

def pairForce (σ : ℝ) (ρ : Pt n → ℝ) (u : Pt n → Pt n) (x y : Pt n) :=
  ρ x • alignmentIntegrand σ ρ u x y

omit [NeZero n] in
theorem pairForce_swap (x y : Pt n) : pairForce σ ρ u y x = -pairForce σ ρ u x y := by
  unfold pairForce alignmentIntegrand
  rw [norm_sub_rev y x]
  module

include hs hd
theorem pairForce_int (hi : Integrable ρ) (hr : ∀ y, |ρ y| ≤ M)
    (hc : Continuous ρ) (hu : Continuous u) (hv : ∀ y, ‖u y‖ ≤ V) :
    Integrable (pairForce σ ρ u).uncurry (volume.prod volume) := by
  have hm : AEStronglyMeasurable (pairForce σ ρ u).uncurry (volume.prod volume) := by
    unfold pairForce alignmentIntegrand Function.uncurry
    apply Measurable.aestronglyMeasurable
    fun_prop
  refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun x =>
    (alignment_zero hs hd hi hr hu hv x).1.smul (ρ x),?_⟩
  apply (hi.abs.mul_const (kernelSize σ M ρ * (2*V))).mono' hm.norm.integral_prod_right'
  filter_upwards with x
  simp only [Function.uncurry_apply_pair,pairForce,norm_smul,Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h,h'⟩ := kernelMass_int hd hi M x
  have he := integral_mono (alignment_zero hs hd hi hr hu hv x).1.norm (h.mul_const (2*V))
    (alignment_majorant hs.le hr hv x)
  rwa [integral_mul_const,h'] at he

end
end EAS.Mild
#print axioms EAS.Mild.pairForce_swap
#print axioms EAS.Mild.pairForce_int

