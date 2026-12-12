import Mathlib

namespace EAS.FlowOntoHalfSpace

variable {X : Type*}

/-- Restrict a surjective map to an invariant region when membership
in that region is equivalent before and after applying the map. -/
theorem restriction_surjective
    (F : X → X) (H : Set X) (honto : Function.Surjective F)
    (hside : ∀ x, F x ∈ H ↔ x ∈ H) :
    Function.Surjective (fun a : H => (⟨F a, (hside a).2 a.property⟩ : H)) := by
  intro y
  obtain ⟨x, hx⟩ := honto y.val
  have hxH : x ∈ H := (hside x).1 (hx.symm ▸ y.property)
  exact ⟨⟨x, hxH⟩, Subtype.ext hx⟩

/-- Forward preservation of the positive side also gives preservation
of the negative side if the map commutes with coordinate reflection. -/
theorem negative_side_of_reflection
    (F R : X → X) (q : X → ℝ)
    (href : ∀ x, q (R x) = -q x)
    (hcomm : ∀ x, F (R x) = R (F x))
    (hpos : ∀ x, 0 < q x → 0 < q (F x)) :
    ∀ x, q x < 0 → q (F x) < 0 := by
  intro x hx
  have hr : 0 < q (R x) := by rw [href]; linarith
  have h := hpos (R x) hr
  rw [hcomm, href] at h
  linarith

/-- A point reaches the positive side exactly when it started there. -/
theorem positive_side_iff
    (F : X → X) (q : X → ℝ)
    (hpos : ∀ x, 0 < q x → 0 < q (F x))
    (hzero : ∀ x, q x = 0 → q (F x) = 0)
    (hneg : ∀ x, q x < 0 → q (F x) < 0) :
    ∀ x, 0 < q (F x) ↔ 0 < q x := by
  intro x
  constructor
  · intro hx
    by_contra! h
    rcases lt_or_eq_of_le h with hn | hz
    · exact (not_lt_of_ge hx.le) (hneg x hn)
    · exact (ne_of_gt hx) (hzero x hz)
  · exact hpos x

/-- A globally onto, reflection-equivariant flow that preserves the
plane and the positive side maps the positive half-space onto itself. -/
theorem positive_halfspace_onto
    (F R : X → X) (q : X → ℝ)
    (honto : Function.Surjective F)
    (href : ∀ x, q (R x) = -q x)
    (hcomm : ∀ x, F (R x) = R (F x))
    (hpos : ∀ x, 0 < q x → 0 < q (F x))
    (hzero : ∀ x, q x = 0 → q (F x) = 0) :
    ∀ y, 0 < q y → ∃ x, 0 < q x ∧ F x = y := by
  have hn := negative_side_of_reflection F R q href hcomm hpos
  have hs := positive_side_iff F q hpos hzero hn
  intro y hy
  obtain ⟨x, hx⟩ := honto y
  exact ⟨x, (hs x).1 (hx.symm ▸ hy), hx⟩

end EAS.FlowOntoHalfSpace

#print axioms EAS.FlowOntoHalfSpace.restriction_surjective
#print axioms EAS.FlowOntoHalfSpace.negative_side_of_reflection
#print axioms EAS.FlowOntoHalfSpace.positive_side_iff
#print axioms EAS.FlowOntoHalfSpace.positive_halfspace_onto
