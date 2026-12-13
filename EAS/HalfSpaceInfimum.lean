import Mathlib

namespace EAS.HalfSpaceInfimum

open scoped BoundedContinuousFunction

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

/-- The spatial infimum over a nonempty region is 1-Lipschitz in the
uniform distance. In particular, the infimum need not be attained. -/
theorem infimum_image_lipschitz
    {X : Type*} [TopologicalSpace X] (H : Set X) (hH : H.Nonempty) :
    LipschitzWith 1 (fun f : X →ᵇ ℝ => sInf (f '' H)) := by
  have : Nonempty H := hH.to_subtype
  apply LipschitzWith.mk_one
  intro f g
  rw [Real.dist_eq, Set.image_eq_range, Set.image_eq_range]
  apply abs_infimum_sub_le
  · simpa only [← Set.image_eq_range] using (f.isBounded_image H).bddBelow
  · simpa only [← Set.image_eq_range] using (g.isBounded_image H).bddBelow
  · intro x
    simpa only [Real.dist_eq] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x.val)

/-- Time continuity in the uniform topology passes to spatial infima
on any fixed nonempty region. -/
theorem infimum_image_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : Set X) (hH : H.Nonempty) {S : Set Y}
    {u : Y → X →ᵇ ℝ} (hu : ContinuousOn u S) :
    ContinuousOn (fun t => sInf (u t '' H)) S :=
  (infimum_image_lipschitz H hH).continuous.comp_continuousOn hu

end EAS.HalfSpaceInfimum

#print axioms EAS.HalfSpaceInfimum.lower_bound_of_flow_onto
#print axioms EAS.HalfSpaceInfimum.infimum_sub_le_of_pointwise
#print axioms EAS.HalfSpaceInfimum.abs_infimum_sub_le

#print axioms EAS.HalfSpaceInfimum.infimum_image_lipschitz
#print axioms EAS.HalfSpaceInfimum.infimum_image_continuousOn
