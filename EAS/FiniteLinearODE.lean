import EAS.LinearPiODE
import EAS.CompactClassicalBounds

namespace EAS.FiniteLinearODE

open Set Filter
open scoped NNReal Topology

/-- Linear ODE existence on the entire compact interval, transported
through a finite continuous linear coordinate system. -/
theorem exists_solution_in_coordinates {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {T : ℝ} (hT : 0 ≤ T) (b : E ≃L[ℝ] (ι → ℝ))
    (A : ℝ → E →L[ℝ] E) (hc : ContinuousOn A (Icc 0 T)) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ContinuousOn γ (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (A s (γ s)) (Icc 0 T) s := by
  let B : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s =>
    b.toContinuousLinearMap.comp ((A s).comp b.symm.toContinuousLinearMap)
  have hBc : ContinuousOn B (Icc 0 T) := by
    exact ((ContinuousLinearMap.compL ℝ (ι → ℝ) E (ι → ℝ) b.toContinuousLinearMap).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (ι → ℝ) E E).flip b.symm.toContinuousLinearMap).continuous.comp_continuousOn hc))
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound B hBc
  obtain ⟨f, hf0, hfc, hfd, _⟩ := EAS.LinearPiODE.exists_solution hT B hBc hK (b x₀)
  refine ⟨fun s => b.symm (f s), by simp only [hf0, b.symm_apply_apply],
    b.symm.continuous.comp_continuousOn hfc, ?_⟩
  intro s hs
  have h := b.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s (hfd s hs)
  simpa only [B, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    b.symm_apply_apply] using h

/-- The basis is chosen from the finite-dimensional normed space, so no
coordinate system is an additional hypothesis of linear ODE existence. -/
theorem exists_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : ℝ} (hT : 0 ≤ T)
    (A : ℝ → E →L[ℝ] E) (hc : ContinuousOn A (Icc 0 T)) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ContinuousOn γ (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (A s (γ s)) (Icc 0 T) s :=
  exists_solution_in_coordinates hT (Module.finBasis ℝ E).equivFunL A hc x₀

end EAS.FiniteLinearODE

#print axioms EAS.FiniteLinearODE.exists_solution
