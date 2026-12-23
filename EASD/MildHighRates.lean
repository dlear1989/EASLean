import EASD.MildHighSize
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


omit [NeZero n] in
theorem high_majorants (Z : StateSpace n (k+1)) :
    let H := multiplicityBound n k * highSize Z
    Real.sqrt (densityJetEnergy (densityHGraphCLM Z.1)) ≤ H ∧
    topWordEnergy Z.2 ≤ H ∧ ‖densityHGraphCLM Z.1‖ ≤ H ∧ 1 ≤ H := by
  have ht := (top_comparison Z.2).2
  have hd := Real.sqrt_le_sqrt (densityJetEnergy_le_card_mul_norm_sq (densityHGraphCLM Z.1))
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at hd
  have ha : 0 ≤ top Z.2 := Real.sqrt_nonneg _
  have hb := norm_nonneg (densityHGraphCLM Z.1)
  have hc : 1 ≤ multiplicityBound n k := by
    unfold multiplicityBound
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hn := high_one Z
  have hl := le_mul_of_one_le_left (zero_le_one.trans hn) hc
  have hx : top Z.2 ≤ highSize Z := by unfold highSize; linarith
  have hy : ‖densityHGraphCLM Z.1‖ ≤ highSize Z := by unfold highSize; linarith
  refine ⟨hd.trans ?_,ht.trans ?_,hy.trans hl,hn.trans hl⟩
  · apply mul_le_mul _ hy hb (zero_le_one.trans hc)
    unfold multiplicityBound
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
  · apply mul_le_mul _ hx ha (zero_le_one.trans hc)
    unfold multiplicityBound
    exact le_add_of_nonneg_left (by positivity)

theorem high_rates (Z : StateSpace n (k+1)) {L : ℝ} (hl : 0 ≤ L)
    (h : coefficientSize hk Z ≤ L) :
    let H := multiplicityBound n k * highSize Z
    densityNormRate hk Z.2 (densityHGraphCLM Z.1) ≤ 2*L*H ∧
    manuscriptVelocityRate (orderBound hk) Z.2 (densityHGraphCLM Z.1) (massClass Z.1) ≤ 3*L*H := by
  obtain ⟨hj,hg,hr,_,_⟩ := low_bounds hk Z h
  obtain ⟨hd,ht,hs,hh⟩ := high_majorants Z
  have hj' : weakJacobianSize (orderBound hk) Z.2 ≤ L :=
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)).trans hj
  have h1 := mul_le_mul hj' hd (Real.sqrt_nonneg _) hl
  have h2 := mul_le_mul hg ht (Real.sqrt_nonneg _) hl
  have h3 := mul_le_mul hj ht (Real.sqrt_nonneg _) hl
  have h4 := mul_le_mul hj' hs (norm_nonneg _) hl
  have h5 := hr.trans (le_mul_of_one_le_right hl hh)
  dsimp only [densityNormRate,manuscriptVelocityRate]
  constructor
  · linarith only [h1,h2]
  · linarith only [h3,h4,h5]

end
end EAS.Mild
#print axioms EAS.Mild.high_majorants
#print axioms EAS.Mild.high_rates