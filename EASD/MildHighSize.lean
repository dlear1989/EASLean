import EASD.MildCoefficientSize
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






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)



variable (hm : (n : ℝ) < 2 * m)

def highSize (Z : StateSpace n (k+1)) :=
  1 + ‖densityHGraphCLM Z.1‖ + top Z.2

omit [NeZero n] in
theorem high_one (Z : StateSpace n (k+1)) : 1 ≤ highSize Z := by
  unfold highSize
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (Real.sqrt_nonneg _)

theorem low_bounds (Z : StateSpace n (k+1)) {L : ℝ} (h : coefficientSize hk Z ≤ L) :
    weakJacobianSize (orderBound hk) Z.2 +
      ‖densityBoundedClass (orderBound hk) (densityHGraphCLM Z.1)‖ + ‖massClass Z.1‖ ≤ L ∧
    densityGradientSize hk (densityHGraphCLM Z.1) +
      ‖densityBoundedClass (orderBound hk) (densityHGraphCLM Z.1)‖ ≤ L ∧
    ‖massClass Z.1‖ * ‖Z.2.val.1‖ ≤ L ∧ ‖Z.2.val.1‖ ≤ L ∧ ‖Z.1.val.2‖ ≤ L := by
  have hj := weakJacobianSize_nonneg (orderBound hk) Z.2
  have hg : 0 ≤ densityGradientSize hk (densityHGraphCLM Z.1) :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb := norm_nonneg (densityBoundedClass (orderBound hk) (densityHGraphCLM Z.1))
  have hr := norm_nonneg (massClass Z.1)
  have hv := norm_nonneg Z.2.val.1
  have hw := norm_nonneg Z.1.val.2
  have hh := mul_nonneg hr hv
  unfold coefficientSize at h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem state_le_high (Z : StateSpace n (k+1)) {L : ℝ} (h : coefficientSize hk Z ≤ L) :
    ‖Z‖ ≤ L + highSize Z := by
  obtain ⟨_,_,_,hv,hw⟩ := low_bounds hk Z h
  have ht : 0 ≤ top Z.2 := Real.sqrt_nonneg _
  have hu := velocity_le_exact Z.2
  have hh := norm_nonneg Z.1.val.1
  have hl := (norm_nonneg _).trans hv
  unfold highSize
  rw [norm_densityHGraph]
  change max (max ‖Z.1.val.1‖ ‖Z.1.val.2‖) ‖Z.2‖ ≤ _
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

end
end EAS.Mild
#print axioms EAS.Mild.highSize
#print axioms EAS.Mild.high_one
#print axioms EAS.Mild.low_bounds
#print axioms EAS.Mild.state_le_high