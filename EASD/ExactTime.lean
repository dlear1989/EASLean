import EASD.ExactComparison
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def Slab.article {σ ε T : ℝ} (p : Slab n k σ ε T) (t : ℝ) :=
  articleSize (p.U t) (p.S t) (p.r t) (p.g t)

/-- The manuscript's common a priori bound in the exact multi-index norms.
A can be any upper bound on the initial size of a family of solutions. -/
theorem article_time {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε T : ℝ}, 0 ≤ ε → ∀ p : Slab n k σ ε T,
      Higher hk p → ∀ A : ℝ, p.article 0 ≤ A →
      ∀ t ∈ Icc 0 T, t ≤ 1/(2*C*A) → p.article t ≤ 2*A := by
  obtain ⟨P,hP,hρ⟩ := density_exact hk
  obtain ⟨Q,hQ,hv⟩ := velocity_exact hk hs hd
  obtain ⟨H,hH,hh⟩ := velocity_derivative_bounds hk
  obtain ⟨C,hC,h⟩ := article_comparison hk hP hQ hH
  refine ⟨C,hC,fun {ε T} hε p q => ?_⟩
  have hl := p.low_bounds hk hs hd hε
  exact h p.U p.S p.r p.g T p.cu p.cs p.cr p.cg (fun t ht => (hl t ht).2.1.le)
    (fun t ht => (hl t ht).2.2) (hρ hε p q) (hv hε p q)
    (p.gradient_estimate hH hε (fun s hst =>
      hh (p.U s) (p.u s) (p.space s hst) (p.repU s (Ioo_subset_Icc_self hst))))

/-- For maximal smooth lifespans the standard blow-up alternative suffices
to ensure all of them extend strictly beyond the common time. -/
theorem uniform_lifespan {σ : ℝ} (hs : 0 < σ) (hd : σ < n) {A : ℝ} (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (ε L : ℝ) (X : ℝ → ℝ), 0 ≤ ε →
      (∀ b ∈ Ico 0 L, ∃ p : Slab n k σ ε b, Nonempty (Higher hk p) ∧
        p.article 0 ≤ A ∧ p.article b = X b) →
      (∀ M : ℝ, ∃ t ∈ Ico 0 L, M < X t) →
      τ < L ∧ ∀ t ∈ Icc 0 τ, X t ≤ 2*A := by
  obtain ⟨C,hC,h⟩ := article_time hk hs hd
  let τ := 1 / (2*C*A)
  refine ⟨τ,by unfold τ; positivity,fun ε L X hε hp hmax => ?_⟩
  have hb (t : ℝ) (ht : t ∈ Ico 0 L) (htt : t ≤ τ) : X t ≤ 2*A := by
    obtain ⟨p,⟨q⟩,ha,he⟩ := hp t ht
    rw [← he]
    exact h hε p q A ha t ⟨ht.1,le_rfl⟩ htt
  have hL : τ < L := by
    by_contra! hle
    obtain ⟨t,ht,ht'⟩ := hmax (2*A)
    exact ht'.not_ge (hb t ht (ht.2.le.trans hle))
  exact ⟨hL,fun t ht => hb t ⟨ht.1,ht.2.trans_lt hL⟩ ht.2⟩

end
end EAS.UniformTime
#print axioms EAS.UniformTime.article_time
#print axioms EAS.UniformTime.uniform_lifespan