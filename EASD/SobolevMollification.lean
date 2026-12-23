import EASD.UniformMollification

open MeasureTheory SobolevSpace SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology

namespace EAS.DataApproximation

/-- All derivative words up to order m, as a finite type. -/
abbrev JetIndex (n m : ℕ) := (k : Fin (m + 1)) × (Fin k.val → Fin n)

/-- The derivative word encoded by a finite jet coordinate. -/
def jetWord {n m : ℕ} (a : JetIndex n m) : List (Fin n) := List.ofFn a.2

/-- Sum of the Lp errors in all derivative coordinates, including order zero. -/
noncomputable def jetError {n m : ℕ} (p : ℝ≥0∞)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : JetIndex n m → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ a, eLpNorm (fun x => PDE.iteratedPartialDeriv (jetWord a) v x - g a x) p volume

/-- Genuine whole-space Sobolev data admit approximation by the same convolution
in every derivative coordinate and in their finite sum. No compact support is imposed. -/
theorem sobolev_approximation {n m : ℕ} (μ : Mollifier n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : GlobalSobolevSpace n m p) :
    ∃ g : JetIndex n m → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ a, MemLp (g a) p volume ∧ HasWeakDerivativeOn univ (jetWord a) u.toFun (g a)) ∧
      (∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (mollify μ ε u.toFun)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ a,
        eLpNorm (PDE.iteratedPartialDeriv (jetWord a) (mollify μ ε u.toFun)) p volume ≤
          eLpNorm (g a) p volume) ∧
      Tendsto (fun ε => jetError p (mollify μ ε u.toFun) g)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hu : MemLp u.toFun p volume := by
    simpa only [domainMeasure, Measure.restrict_univ] using u.memLp
  have hw (a : JetIndex n m) :
      ∃ g, MemLp g p volume ∧ HasWeakDerivativeOn univ (jetWord a) u.toFun g ∧
        (jetWord a = [] → g = u.toFun) := by
    by_cases hz : a.1.val = 0
    · refine ⟨u.toFun, hu, ?_, fun _ => rfl⟩
      have hn : jetWord a = [] := List.length_eq_zero_iff.mp (by simpa [jetWord] using hz)
      rw [hn]
      exact hasWeakDerivativeOn_nil (by
        simpa only [locallyIntegrableOn_univ] using hu.locallyIntegrable (Fact.out : 1 ≤ p))
    · obtain ⟨g, hg, hwg⟩ := u.weak_derivs_inLp (jetWord a) (by
        simpa [jetWord] using Nat.le_of_lt_succ a.1.isLt)
      refine ⟨g, by simpa only [domainMeasure, Measure.restrict_univ] using hg, hwg, ?_⟩
      intro hn
      have hz0 : a.1.val = 0 := by simpa [jetWord] using congrArg List.length hn
      exact (hz hz0).elim
  choose g hg hwg hzero using hw
  refine ⟨g, fun a => ⟨hg a, hwg a⟩,
    fun ε hε => mollify_contDiff_of_pos μ hε _ (hu.locallyIntegrable (Fact.out : 1 ≤ p)), ?_⟩
  have hconv (a : JetIndex n m) :
      Tendsto (fun ε => eLpNorm
        (fun x => PDE.iteratedPartialDeriv (jetWord a) (mollify μ ε u.toFun) x - g a x) p volume)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    by_cases hn : jetWord a = []
    · have hga : g a = u.toFun := hzero a hn
      simpa [hn, PDE.iteratedPartialDeriv, hga] using tendsto_eLpNorm_mollify_sub μ hp hu
    · exact EAS.DensityApproximation.mollify_weak_derivative_Lp μ hp hn
        (hu.locallyIntegrable (Fact.out : 1 ≤ p)) (hg a) (hwg a)
  constructor
  · intro ε hε a
    by_cases hn : jetWord a = []
    · simpa [hn, PDE.iteratedPartialDeriv, hzero a hn] using
        MollifyLp.eLpNorm_mollify_le μ hε hp hu
    · have heq := iteratedPartialDeriv_mollify_eq_mollify_of_hasWeakDerivative_univ
        μ hε hn (hu.locallyIntegrable (Fact.out : 1 ≤ p)) (hwg a)
      change eLpNorm (fun x => PDE.iteratedPartialDeriv (jetWord a)
        (mollify μ ε u.toFun) x) p volume ≤ _
      rw [heq]
      exact MollifyLp.eLpNorm_mollify_le μ hε hp (hg a)
  · simpa [jetError] using tendsto_finsetSum Finset.univ (fun a _ => hconv a)

end EAS.DataApproximation

#print axioms EAS.DataApproximation.sobolev_approximation
