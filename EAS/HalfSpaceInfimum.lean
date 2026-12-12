import Mathlib

namespace EAS.HalfSpaceInfimum

variable {H : Type*} [Nonempty H]

/-- A lower bound along every trajectory controls the spatial infimum. -/
theorem lower_bound_of_flow_onto
    (X : H → H) (hX : Function.Surjective X)
    (v : H → ℝ) (L : ℝ)
    (h : ∀ a, L ≤ v (X a)) :
    L ≤ sInf (Set.range v) := by
  apply le_csInf (Set.range_nonempty v)
  rintro z ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := hX x
  simpa only [ha] using h a

/-- A uniform one-sided estimate transfers to spatial infima. -/
theorem infimum_sub_le_of_pointwise
    (f g : H → ℝ) (δ : ℝ)
    (hf : BddBelow (Set.range f))
    (h : ∀ x, f x - g x ≤ δ) :
    sInf (Set.range f) - sInf (Set.range g) ≤ δ := by
  have hlow : sInf (Set.range f) - δ ≤ sInf (Set.range g) := by
    apply le_csInf (Set.range_nonempty g)
    rintro z ⟨x, rfl⟩
    have hfx : sInf (Set.range f) ≤ f x := csInf_le hf ⟨x, rfl⟩
    linarith [h x]
  linarith

/-- The infimum inherits a uniform modulus of continuity. -/
theorem abs_infimum_sub_le
    (f g : H → ℝ) (δ : ℝ)
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ x, |f x - g x| ≤ δ) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ δ := by
  have hfg := infimum_sub_le_of_pointwise f g δ hf
    (fun x => (abs_le.mp (h x)).2)
  have hgf := infimum_sub_le_of_pointwise g f δ hg (by
    intro x
    have hx := (abs_le.mp (h x)).1
    linarith)
  exact abs_le.mpr ⟨by linarith, hfg⟩

end EAS.HalfSpaceInfimum

#print axioms EAS.HalfSpaceInfimum.lower_bound_of_flow_onto
#print axioms EAS.HalfSpaceInfimum.infimum_sub_le_of_pointwise
#print axioms EAS.HalfSpaceInfimum.abs_infimum_sub_le
