import Mathlib

namespace EAS.HalfSpaceBoundary

open Set Filter
open scoped Topology

/-- An odd component vanishes at every fixed point of the reflection. -/
theorem zero_at_reflection_fixed_point
    {X : Type*} (R : X → X) (v : X → ℝ) {x : X}
    (hfix : R x = x) (hodd : ∀ y, v (R y) = -v y) :
    v x = 0 := by
  have h := hodd x
  rw [hfix] at h
  linarith

/-- Interior values approaching a boundary value control the infimum
on the open region, even if the infimum is never attained. -/
theorem infimum_le_boundary_value
    {X : Type*} [TopologicalSpace X]
    (H : Set X) (v : X → ℝ) {x : X} (y : ℕ → X)
    (hy : ∀ k, y k ∈ H)
    (hlim : Tendsto y atTop (𝓝 x))
    (hc : ContinuousAt v x)
    (hb : BddBelow (v '' H)) :
    sInf (v '' H) ≤ v x := by
  have hvalues : Tendsto (fun k => v (y k)) atTop (𝓝 (v x)) :=
    hc.tendsto.comp hlim
  have hlower (k : ℕ) : sInf (v '' H) ≤ v (y k) :=
    csInf_le hb ⟨y k, hy k, rfl⟩
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := sInf (v '' H))) hvalues
    (Filter.Eventually.of_forall hlower)

/-- The spatial infimum of a continuous odd component is nonpositive
when interior points approach a fixed point of the reflection. -/
theorem infimum_nonpos_of_odd_boundary
    {X : Type*} [TopologicalSpace X]
    (H : Set X) (R : X → X) (v : X → ℝ) {x : X} (y : ℕ → X)
    (hfix : R x = x) (hodd : ∀ z, v (R z) = -v z)
    (hy : ∀ k, y k ∈ H) (hlim : Tendsto y atTop (𝓝 x))
    (hc : ContinuousAt v x) (hb : BddBelow (v '' H)) :
    sInf (v '' H) ≤ 0 := by
  have h := infimum_le_boundary_value H v y hy hlim hc hb
  rwa [zero_at_reflection_fixed_point R v hfix hodd] at h

/-- Express the same infimum using functions defined on the subtype H,
as required by the sign propagation theorem. -/
theorem range_restriction_eq_image
    {X : Type*} (H : Set X) (v : X → ℝ) :
    Set.range (fun z : H => v z.val) = v '' H := by
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

end EAS.HalfSpaceBoundary

#print axioms EAS.HalfSpaceBoundary.zero_at_reflection_fixed_point
#print axioms EAS.HalfSpaceBoundary.infimum_le_boundary_value
#print axioms EAS.HalfSpaceBoundary.infimum_nonpos_of_odd_boundary
#print axioms EAS.HalfSpaceBoundary.range_restriction_eq_image
