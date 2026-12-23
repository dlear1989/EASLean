import EASD.ExactVelocity
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

/-- Norm convention of the manuscript, with m = k+1. -/
def articleSize (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :=
  1 + ‖S‖ + (‖r‖ + ‖g‖) + ‖U.val.1‖ + top U

def multiplicityBound (n k : ℕ) : ℝ :=
  1 + Real.sqrt (Fintype.card (JetIndex n (k+1))) + Real.sqrt (Fintype.card (Fin (k+2) → Fin n))

theorem articleSize_one (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :
    1 ≤ articleSize U S r g := by
  have ht : 0 ≤ top U := Real.sqrt_nonneg _
  unfold articleSize
  linarith only [norm_nonneg S,norm_nonneg r,norm_nonneg g,norm_nonneg U.val.1,ht]

theorem size_comparison (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n) :
    articleSize U S r g ≤ size U S r g ∧
    size U S r g ≤ multiplicityBound n k * articleSize U S r g := by
  have hs := Real.le_sqrt_of_sq_le (norm_sq_le_densityJetEnergy S)
  have he := top_comparison U
  have hd := Real.sqrt_le_sqrt (densityJetEnergy_le_card_mul_norm_sq S)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _)] at hd
  constructor
  · unfold articleSize size
    linarith only [hs,he.1]
  let X := articleSize U S r g
  have ht : 0 ≤ top U := Real.sqrt_nonneg _
  have hx : ‖S‖ + top U ≤ X := by
    unfold X articleSize
    linarith only [norm_nonneg r,norm_nonneg g,norm_nonneg U.val.1]
  have h1 := hd.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right ht).trans hx) (Real.sqrt_nonneg _))
  have h2 := he.2.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (norm_nonneg S)).trans hx) (Real.sqrt_nonneg _))
  have h3 : 1 + ‖r‖ + ‖g‖ + ‖U.val.1‖ ≤ X := by
    unfold X articleSize
    linarith only [norm_nonneg S,ht]
  change _ ≤ multiplicityBound n k * X
  unfold size multiplicityBound
  linarith only [h1,h2,h3]

theorem articleSize_continuous {U : ℝ → Flow n k} {S : ℝ → W^{k+1,2}(ℝ^n)}
    {r : ℝ → Mass n} {g : ℝ → Grad n} {I : Set ℝ}
    (hu : ContinuousOn U I) (hs : ContinuousOn S I)
    (hr : ContinuousOn r I) (hg : ContinuousOn g I) :
    ContinuousOn (fun s => articleSize (U s) (S s) (r s) (g s)) I := by
  have hv : ContinuousOn (fun s => ‖(U s).val.1‖) I :=
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hu).norm
  exact (((continuousOn_const.add hs.norm).add (hr.norm.add hg.norm)).add hv).add
      (top_continuous.comp_continuousOn hu)

theorem article_quadratic [NeZero n] (hk : (n : ℝ) < 2 * k)
    {P Q H : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Flow n k) (S : W^{k+1,2}(ℝ^n)) (r : Mass n) (g : Grad n),
      jointRate hk P Q H U S r g ≤ C * articleSize U S r g ^ 2 := by
  obtain ⟨C,hC,h⟩ := joint_quadratic hk hP hQ hH
  refine ⟨C * multiplicityBound n k ^ 2,by unfold multiplicityBound; positivity,fun U S r g => ?_⟩
  apply (h U S r g).trans
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (size_bounds U S r g).1) (size_comparison U S r g).2 2) hC.le

end
end EAS.UniformTime
#print axioms EAS.UniformTime.articleSize_one
#print axioms EAS.UniformTime.size_comparison
#print axioms EAS.UniformTime.articleSize_continuous
#print axioms EAS.UniformTime.article_quadratic