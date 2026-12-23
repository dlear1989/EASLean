import EASD.MomentFatou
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

include hk hs hd
theorem EulerPath.weight_increment (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    {f : Pt n → ℝ} {M : ℝ} (hf : ContDiff ℝ 1 f) (hm : ∀ x, ‖f x‖ ≤ M)
    (hl : ∀ x, ‖fderiv ℝ f x‖ ≤ 1) (j : t ∈ Icc (0:ℝ) T) :
    weightedMass f (c.rho t) ≤ weightedMass f (c.rho 0) +
      ‖massClass Z.1‖ * ‖Z.2.val.1‖ * t := by
  refine c.classical_induction hk hs hd hp (fun s r _ => weightedMass f r ≤
    weightedMass f (c.rho 0) + ‖massClass Z.1‖ * ‖Z.2.val.1‖ * s) (by simp) ?_ j
  intro a S b hi r hr
  have hh := b.weight_increment hf hm hl hr
  obtain ⟨_,he,hv⟩ := c.propagate hk hs hd hp a
  rw [he] at hh
  refine hh.trans ((add_le_add hi (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hr.1)).trans (le_of_eq ?_))
  ring

theorem EulerPath.first_moment (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    (hi : Integrable (fun x => c.rho 0 x * ‖x‖)) (j : t ∈ Icc (0:ℝ) T) :
    Integrable (fun x => c.rho t x * ‖x‖) ∧
      (∫ x, c.rho t x * ‖x‖) ≤ (∫ x, c.rho 0 x * ‖x‖) + ‖massClass Z.1‖ * ‖Z.2.val.1‖ * t := by
  let δ := fun i : ℕ => ((i:ℝ)+1)⁻¹
  have hd' (i) : 0 < δ i := by unfold δ; positivity
  have hm (i) (x : Pt n) : ‖momentWeight (δ i) x‖ ≤ (δ i)⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (moment_bounds (hd' i) x).1]
    exact (moment_bounds (hd' i) x).2.2
  have hw (s) (a : s ∈ Icc (0:ℝ) T) (i) :
      Integrable (fun x => c.rho s x * momentWeight (δ i) x) := by
    have H : Integrable (c.rho s) := (density_L1_representative _ _ (c.density ⟨s,a⟩)).1
    refine (H.norm.mul_const (δ i)⁻¹).mono'
      ((c.spaceR s).continuous.mul (moment_reg (hd' i)).1.continuous).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hm i x) (norm_nonneg _)
  have hs' := c.positive_data hk hs hd hp
  refine mass_fatou (hw t j) (fun i x => mul_nonneg (hs' t j x) (moment_bounds (hd' i) x).1)
    ((c.spaceR t).continuous.mul continuous_norm) (fun x => (moment_limit x).const_mul _) ?_
  intro i
  obtain ⟨a,b⟩ := moment_reg (n:=n) (hd' i)
  apply (c.weight_increment hk hs hd hp a (hm i) b j).trans
  apply add_le_add_left
  have j0 := left_mem_Icc.mpr c.positive.le
  exact integral_mono (hw 0 j0 i) hi fun x =>
    mul_le_mul_of_nonneg_left (moment_bounds (hd' i) x).2.1 (hs' 0 j0 x)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.weight_increment
#print axioms EAS.Mild.EulerPath.first_moment

