import Mathlib

namespace EAS.MaximalLifespan

/-- Bounds at every observation time bound a finite endpoint. -/
theorem endpoint_le_of_observation_bound
    {T L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t : ℝ, 0 ≤ t → t < T → t < L) : T ≤ L := by
  by_contra! hLT
  exact (lt_irrefl L) (h L hL hLT)

/-- This includes an infinite maximal endpoint, without assuming in advance
that the classical lifespan is finite. -/
theorem extended_endpoint_le_of_observation_bound
    {T : WithTop ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → t < L) :
    T ≤ (L : WithTop ℝ) := by
  by_contra! hLT
  exact (lt_irrefl L) (h L hL hLT)

/-- Specialize the endpoint argument to the reciprocal Riccati time. -/
theorem lifespan_le_reciprocal
    {T : WithTop ℝ} {g₀ : ℝ} (hg : g₀ < 0)
    (h : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → t < 1 / (-g₀)) :
    T ≤ ((1 / (-g₀) : ℝ) : WithTop ℝ) :=
  extended_endpoint_le_of_observation_bound
    (one_div_pos.mpr (neg_pos.mpr hg)).le h

/-- A global classical interval cannot obey the reciprocal bound. -/
theorem excludes_global_interval {g₀ : ℝ} (hg : g₀ < 0) :
    ¬ (∀ t : ℝ, 0 ≤ t → t < 1 / (-g₀)) := by
  intro h
  exact (lt_irrefl _) (h _ (one_div_pos.mpr (neg_pos.mpr hg)).le)

end EAS.MaximalLifespan

#print axioms EAS.MaximalLifespan.endpoint_le_of_observation_bound
#print axioms EAS.MaximalLifespan.extended_endpoint_le_of_observation_bound
#print axioms EAS.MaximalLifespan.lifespan_le_reciprocal
#print axioms EAS.MaximalLifespan.excludes_global_interval
