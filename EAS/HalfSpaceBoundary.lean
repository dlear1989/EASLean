import Mathlib
import EAS.Reflection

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

/-- The open coordinate half-space is nonempty. -/
theorem positive_halfspace_nonempty {n : ℕ} (j : Fin n) :
    ({x : EuclideanSpace ℝ (Fin n) | 0 < x j} : Set _).Nonempty := by
  refine ⟨EuclideanSpace.single j 1, ?_⟩
  simp

set_option maxHeartbeats 800000 in
/-- Approach the origin from the open coordinate half-space. Oddness
and continuity give a nonpositive infimum without a boundary minimizer. -/
theorem infimum_nonpos_of_odd_coordinate
    {n : ℕ} (j : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hodd : ∀ x, v (EAS.reflectCoord j x) = -v x)
    (hc : ContinuousAt v 0)
    (hb : BddBelow (v '' {x | 0 < x j})) :
    sInf (v '' {x | 0 < x j}) ≤ 0 := by
  let y : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k => (1 / ((k : ℝ) + 1)) • EuclideanSpace.single j 1
  have hy (k : ℕ) : y k ∈ {x | 0 < x j} := by
    change 0 < (y k) j
    simp only [y, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    positivity
  have hlim : Tendsto y atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))
  have hfix : EAS.reflectCoord j (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    simp only [EAS.reflectCoord_apply, PiLp.zero_apply, neg_zero, ite_self]
  exact infimum_nonpos_of_odd_boundary {x | 0 < x j}
    (EAS.reflectCoord j) v y hfix hodd hy hlim hc hb

end EAS.HalfSpaceBoundary

#print axioms EAS.HalfSpaceBoundary.zero_at_reflection_fixed_point
#print axioms EAS.HalfSpaceBoundary.infimum_le_boundary_value
#print axioms EAS.HalfSpaceBoundary.infimum_nonpos_of_odd_boundary
#print axioms EAS.HalfSpaceBoundary.range_restriction_eq_image

#print axioms EAS.HalfSpaceBoundary.infimum_nonpos_of_odd_coordinate

#print axioms EAS.HalfSpaceBoundary.positive_halfspace_nonempty
