import EASD.LifePBound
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
set_option maxHeartbeats 320000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

def shiftGap {E : Type*} [Sub E] (f : Pt n → E) (z : Pt n) (x : Pt n) :=
  f (x+z) - f x

omit [NeZero n] in
theorem gap_int {r : Pt n → ℝ} (hi : Integrable r) (z : Pt n) : Integrable (shiftGap r z) :=
  ((measurePreserving_add_right volume z).integrable_comp_of_integrable hi).sub hi

omit [NeZero n] in
theorem gap_subadd {r : Pt n → ℝ} (hi : Integrable r) (z w : Pt n) :
    (∫ x, |shiftGap r (z+w) x|) ≤
      (∫ x, |shiftGap r z x|) + ∫ x, |shiftGap r w x| := by
  let f := fun x => |shiftGap r z x|
  have hf0 : Integrable f := (gap_int hi z).abs
  have hf := (measurePreserving_add_right (volume : Measure (Pt n)) w).integrable_comp_of_integrable hf0
  change Integrable (fun x => f (x+w)) at hf
  change _ ≤ (∫ x, f x) + _
  rw [← integral_add_right_eq_self f w,← integral_add hf (gap_int hi w).abs]
  apply integral_mono (gap_int hi _).abs (hf.add (gap_int hi w).abs)
  intro x
  simp only [Pi.add_apply,f,shiftGap]
  rw [show x+(z+w) = x+w+z by abel]
  exact abs_sub_le _ _ _

omit [NeZero n] in
theorem EulerPath.axis_gap (i : Fin n) (h t : ℝ) :
    (∫ x, |shiftGap (c.R t) (coordinateStep i h) x|) ≤ |h| *c.J t := by
  by_cases hh : h = 0
  · simp [hh,coordinateStep,shiftGap]
  have he (x) : |shiftGap (c.R t) (coordinateStep i h) x| =
      |h| * |spatialDQ i h (c.R t) x| := by
    unfold shiftGap spatialDQ
    rw [abs_mul,abs_inv,← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hh),one_mul]
  simp_rw [he]
  rw [integral_const_mul,(density_L1_representative _ _ (c.diff_ae i h t)).2]
  exact mul_le_mul_of_nonneg_left (c.diff_bound i hh t) (abs_nonneg _)

omit [NeZero n] in
theorem EulerPath.shift_gap (z : Pt n) (t : ℝ) :
    (∫ x, |shiftGap (c.R t) z x|) ≤ (n:ℝ)*c.J t*‖z‖ := by
  have hi : Integrable (c.R t) :=
    (density_L1_representative _ _ (c.density (projIcc 0 T c.positive.le t))).1
  have he (s : Finset (Fin n)) :
      (∫ x, |shiftGap (c.R t) (∑ i ∈ s, coordinateStep i (z i)) x|) ≤
        ∑ _i ∈ s, ‖z‖*c.J t := by
    induction s using Finset.induction_on with
    | empty => simp [shiftGap]
    | @insert i s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact (gap_subadd hi _ _).trans (add_le_add ((c.axis_gap i _ t).trans
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (c.J_pos t))) ih)
  have hz : ∑ i : Fin n, coordinateStep i (z i) = z := by
    ext j
    simp [coordinateStep,Pi.single_apply]
  have hh := he Finset.univ
  rw [hz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (le_of_eq (by ring))

end
end EAS.Mild
#print axioms EAS.Mild.gap_int
#print axioms EAS.Mild.gap_subadd
#print axioms EAS.Mild.EulerPath.axis_gap
#print axioms EAS.Mild.EulerPath.shift_gap

