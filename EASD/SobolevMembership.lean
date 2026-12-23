import EASD.SobolevMollification
import PDE.Spaces.Sobolev.Approximation.VectorValued.Mollification.WeakDerivatives

open MeasureTheory SobolevSpace SobolevSpace.Approximation Set
open scoped ENNReal Topology

namespace EAS.DataApproximation

/-- The actual smooth convolution belongs to the same whole-space Sobolev space,
not just to a collection of independently regularized derivative rows. -/
theorem mollify_mem_sobolev {n m : ℕ} (μ : Mollifier n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : GlobalSobolevSpace n m p) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : GlobalSobolevSpace n m p, v.toFun = mollify μ ε u.toFun := by
  have hu : MemLp u.toFun p volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using u.memLp
  have hs := mollify_contDiff_of_pos μ hε u.toFun (hu.locallyIntegrable (Fact.out : 1 ≤ p))
  have hm : MemLp (mollify μ ε u.toFun) p volume :=
    (MollifyLp.eLpNorm_mollify_le μ hε hp hu).trans_lt hu
  have hd (α : List (Fin n)) (hα : α.length ≤ m) :
      HasWeakDerivativeInLpOn univ α p (mollify μ ε u.toFun) := by
    refine ⟨PDE.iteratedPartialDeriv α (mollify μ ε u.toFun), ?_, ?_⟩
    · simp only [domainMeasure, Measure.restrict_univ]
      by_cases hn : α = []
      · simpa [hn, PDE.iteratedPartialDeriv] using hm
      · obtain ⟨g, hg, hw⟩ := u.weak_derivs_inLp α hα
        have hg' : MemLp g p volume := by
          simpa only [domainMeasure, Measure.restrict_univ] using hg
        have heq := iteratedPartialDeriv_mollify_eq_mollify_of_hasWeakDerivative_univ
          μ hε hn (hu.locallyIntegrable (Fact.out : 1 ≤ p)) hw
        change MemLp (fun x => PDE.iteratedPartialDeriv α (mollify μ ε u.toFun) x) p volume
        rw [heq]
        exact (MollifyLp.eLpNorm_mollify_le μ hε hp hg').trans_lt hg'
    · exact hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiffOn isOpen_univ
        (hs.of_le (by simp)).contDiffOn α le_rfl
  exact ⟨⟨mollify μ ε u.toFun,
    by simpa only [domainMeasure, Measure.restrict_univ] using hm, hd⟩, rfl⟩

end EAS.DataApproximation

#print axioms EAS.DataApproximation.mollify_mem_sobolev
