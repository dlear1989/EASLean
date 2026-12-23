import EASD.ViscousContinuation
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





theorem row_le_gradient (R : DensitySpace n k) (i : Fin n) :
    ‖R.val.2.val (singleDerivIndex n i)‖ ≤ ‖gradientClass R‖ := by
  let V := R.val.2.val (singleDerivIndex n i)
  have he : ‖wholeSpaceRowCLM 1 V‖ = ‖V‖ := by
    unfold wholeSpaceRowCLM
    exact LinearIsometry.norm_map _ _
  change ‖V‖ ≤ _
  rw [← he]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [wholeSpaceRowCLM_ae 1 V,gradientClass_ae R i] with x hx hy
  rw [hx,← show gradientClass R x i = V x from hy]
  exact PiLp.norm_apply_le (gradientClass R x) i

theorem w11_le (R : DensitySpace n k) :
    ‖R.val.2‖ ≤ ‖massClass R‖ + n * ‖gradientClass R‖ := by
  have hh : ‖massClass R‖ = ‖R.val.2.val (baseIndex n 1)‖ := by
    unfold massClass wholeSpaceRowCLM
    exact LinearIsometry.norm_map _ _
  rw [hh]
  have hw := PiLp.norm_le_sum_norm R.val.2.val
  rw [sum_derivIndex_one] at hw
  apply hw.trans
  apply add_le_add le_rfl
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_le_gradient R i)

theorem velocity_le_exact (U : VelocitySpace n k (Pt n)) :
    ‖U‖ ≤ ‖U.val.1‖ + top U := by
  have ht : 0 ≤ top U := Real.sqrt_nonneg _
  have hh : ‖U.val.2‖ ≤ top U := by
    apply (pi_norm_le_iff_of_nonneg ht).mpr
    intro a
    rw [word_eq U a]
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖U.val.2 (word b)‖)
      (Finset.mem_univ (wordIndex a))
  exact max_le (le_add_of_nonneg_right ht) (hh.trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem state_le_exact (Z : StateSpace n (k+1)) :
    ‖Z‖ ≤ (1+n:ℝ) * initialSize Z := by
  have ht : 0 ≤ top Z.2 := Real.sqrt_nonneg _
  have hv := velocity_le_exact Z.2
  have hw := w11_le Z.1
  unfold initialSize articleSize
  rw [norm_densityHGraph]
  change max (max ‖Z.1.val.1‖ ‖Z.1.val.2‖) ‖Z.2‖ ≤ _
  refine max_le (max_le ?_ ?_) ?_ <;>
    nlinarith [norm_nonneg Z.1.val.1,norm_nonneg (massClass Z.1),norm_nonneg (gradientClass Z.1),
      norm_nonneg Z.2.val.1,Nat.cast_nonneg (α := ℝ) n]

end
end EAS.Mild
#print axioms EAS.Mild.row_le_gradient
#print axioms EAS.Mild.w11_le
#print axioms EAS.Mild.velocity_le_exact
#print axioms EAS.Mild.state_le_exact