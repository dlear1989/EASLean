import EASD.DensityL1
import PDE.Spaces.Sobolev.Approximation.Mollification.WeakDerivatives

open MeasureTheory SobolevSpace
open SobolevSpace.Approximation
open scoped ENNReal Topology

namespace EAS.DensityApproximation

/-- Smooth positive-scale approximants converge globally with their actual first derivatives.
The rows are identified with weak derivatives, rather than assumed independent functions. -/
theorem mollify_density_W11 {n : ℕ} (μ : Mollifier n)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : MemLp ρ 1 volume) (hg : ∀ j, MemLp (g j) 1 volume)
    (hweak : ∀ j, HasWeakDerivativeOn Set.univ [j] ρ (g j)) :
    (∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (mollify μ ε ρ)) ∧
    Filter.Tendsto
      (fun ε => eLpNorm (fun x => mollify μ ε ρ x - ρ x) 1 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
    (∀ j, Filter.Tendsto
      (fun ε => eLpNorm (fun x => PDE.iteratedPartialDeriv [j] (mollify μ ε ρ) x - g j x)
        1 volume) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) := by
  obtain ⟨hbase, hrows⟩ := mollify_density_and_rows μ ρ g hρ hg
  refine ⟨fun ε hε => mollify_contDiff_of_pos μ hε ρ (hρ.locallyIntegrable le_rfl),
    hbase, fun j => (hrows j).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) → ℝ => eLpNorm (fun x => v x - g j x) 1 volume)
    (iteratedPartialDeriv_mollify_eq_mollify_of_hasWeakDerivative_univ
      μ hε (by simp) (hρ.locallyIntegrable le_rfl) (hweak j)).symm

/-- The finite sum of the density and first-derivative L¹ errors tends to zero. -/
theorem mollify_density_W11_error {n : ℕ} (μ : Mollifier n)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : MemLp ρ 1 volume) (hg : ∀ j, MemLp (g j) 1 volume)
    (hweak : ∀ j, HasWeakDerivativeOn Set.univ [j] ρ (g j)) :
    Filter.Tendsto
      (fun ε => eLpNorm (fun x => mollify μ ε ρ x - ρ x) 1 volume +
        ∑ j : Fin n, eLpNorm
          (fun x => PDE.iteratedPartialDeriv [j] (mollify μ ε ρ) x - g j x) 1 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  obtain ⟨_, hbase, hrows⟩ := mollify_density_W11 μ ρ g hρ hg hweak
  simpa using hbase.add (tendsto_finsetSum Finset.univ (fun j _ => hrows j))

/-- Convergence of a genuine weak derivative in any finite Lᵖ space.
Only local integrability is required of the original function, so p=2 does
not impose an unwanted L² assumption on the velocity itself. -/
theorem mollify_weak_derivative_Lp {n : ℕ} (μ : Mollifier n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {α : List (Fin n)} (hα : α ≠ [])
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable f volume) (hg : MemLp g p volume)
    (hweak : HasWeakDerivativeOn Set.univ α f g) :
    Filter.Tendsto
      (fun ε => eLpNorm
        (fun x => PDE.iteratedPartialDeriv α (mollify μ ε f) x - g x) p volume)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  apply (tendsto_eLpNorm_mollify_sub μ hp hg).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) → ℝ => eLpNorm (fun x => v x - g x) p volume)
    (iteratedPartialDeriv_mollify_eq_mollify_of_hasWeakDerivative_univ
      μ hε hα hf hweak).symm

/-- The nonnegative density used for the viscous initial data remains nonnegative. -/
theorem mollify_density_nonneg {n : ℕ} (μ : Mollifier n)
    {ε : ℝ} (hε : 0 < ε) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mollify μ ε ρ x := by
  unfold mollify MeasureTheory.convolution
  apply integral_nonneg
  intro y
  exact mul_nonneg (scaled_nonneg μ hε y) (hρ (x - y))

end EAS.DensityApproximation

#print axioms EAS.DensityApproximation.mollify_density_W11
#print axioms EAS.DensityApproximation.mollify_density_nonneg

#print axioms EAS.DensityApproximation.mollify_density_W11_error
#print axioms EAS.DensityApproximation.mollify_weak_derivative_Lp
