import EASD.ExactInitialClasses
open SobolevSpace.Approximation Filter
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k m : ℕ}

def initialSize (d : StateSpace n (k+1)) :=
  articleSize d.2 (densityHGraphCLM d.1) (massClass d.1) (gradientClass d.1)

theorem initial_one (d : StateSpace n (k+1)) : 1 ≤ initialSize d :=
  articleSize_one _ _ _ _

theorem top_mollify_le (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
    (U : VelocitySpace n k (Pt n)) : top (mollifyVelocity μ hδ U) ≤ top U := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro b _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mollifyTop_le μ hδ (U.val.2 (word b))) 2

theorem L1_mollify_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
    {u v : Lp F 1 (volume : Measure (Pt n))}
    (he : (v : Pt n → F) =ᵐ[volume] mollifyVector μ δ u) :
    ‖v‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae he,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (MollifyLp.eLpNorm_mollifyVector_le μ hδ (by norm_num) (Lp.memLp u))

theorem initial_mollify_le (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ) (d : StateSpace n (k+1)) :
    initialSize (mollifyState μ hδ d) ≤ initialSize d := by
  have hh : ‖densityHGraphCLM (mollifyDensity μ hδ d.1)‖ ≤ ‖densityHGraphCLM d.1‖ := by
    rw [norm_densityHGraph,norm_densityHGraph]
    exact VectorValued.norm_mollify_le μ hδ (by norm_num) d.1.val.1
  have hr := L1_mollify_le μ hδ (massClass_mollify μ hδ d.1)
  have hg := L1_mollify_le μ hδ (gradientClass_mollify μ hδ d.1)
  exact add_le_add (add_le_add (add_le_add (add_le_add_right hh 1) (add_le_add hr hg))
    (norm_mollifyBase_le μ hδ d.2.val.1)) (top_mollify_le μ hδ d.2)

/-- The four initial traces in the same graph as the mollified data. -/
def Starts [NeZero n] {σ ε T : ℝ} (p : Slab n k σ ε T) (d : StateSpace n (k+1)) : Prop :=
  p.U 0 = d.2 ∧ p.S 0 = densityHGraphCLM d.1 ∧ p.r 0 = massClass d.1 ∧
    p.g 0 = gradientClass d.1

theorem starts_size [NeZero n] {σ ε T : ℝ} {p : Slab n k σ ε T} {d : StateSpace n (k+1)}
    (hi : Starts p d) : p.article 0 = initialSize d := by
  unfold Slab.article initialSize
  simp only [hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]

theorem mollified_time [NeZero n] (hk : (n : ℝ) < 2 * k)
    {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : StateSpace n (k+1)) (μ : Mollifier n) {ε T : ℝ}
      (hε : 0 < ε) (p : Slab n k σ ε T), Higher hk p →
      Starts p (mollifyState μ hε d) →
      ∀ t ∈ Icc 0 T, t ≤ 1/(2*C*initialSize d) → p.article t ≤ 2*initialSize d := by
  obtain ⟨C,hC,h⟩ := article_time hk hs hd
  refine ⟨C,hC,fun d μ {ε T} hε p q hi => ?_⟩
  exact h hε.le p q (initialSize d) ((starts_size hi).trans_le (initial_mollify_le μ hε d))

end
end EAS.UniformTime
#print axioms EAS.UniformTime.initial_one
#print axioms EAS.UniformTime.top_mollify_le
#print axioms EAS.UniformTime.L1_mollify_le
#print axioms EAS.UniformTime.initial_mollify_le
#print axioms EAS.UniformTime.starts_size
#print axioms EAS.UniformTime.mollified_time