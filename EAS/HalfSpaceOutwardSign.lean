import EAS.HalfSpaceDifferentialSign
import EAS.HalfSpaceInfimum
import EAS.HalfSpaceBoundary
import EAS.OutwardProduct

namespace EAS.HalfSpaceOutwardSign

open scoped BoundedContinuousFunction

open Set MeasureTheory

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The sign argument of `lem:outward-sign` in the manuscript, conditional
on the reflected equation and a surjective flow on the coordinate half-space.
Time continuity in the uniform topology and oddness supply the continuity
and nonpositivity of the infimum, rather than assuming either property.
The conclusion is the full-space product sign `eq:preserved-sign`.
The PDE must still supply the flow, parities, derivative identity, and
integrability and uniform mass bound of the reflected source weights. -/
theorem outward_sign_of_reflected_equation
    (j : Fin n) {T C : ℝ}
    (u : ℝ → E →ᵇ ℝ)
    (X : ℝ → {x : E // 0 < x j} → {x : E // 0 < x j})
    (dz b : {x : E // 0 < x j} → ℝ → ℝ)
    (A : {x : E // 0 < x j} → ℝ → {x : E // 0 < x j} → ℝ)
    {μ : Measure {x : E // 0 < x j}}
    (hC : 0 ≤ C)
    (hu : ContinuousOn u (Icc 0 T))
    (hodd : ∀ t ∈ Icc 0 T, ∀ x, u t (EAS.reflectCoord j x) = -u t x)
    (hinit : ∀ x, 0 ≤ x j * u 0 x)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hz : ∀ a, ContinuousOn (fun s => u s (X s a).val) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (b a) (Icc 0 T))
    (hbpos : ∀ a s, s ∈ Icc 0 T → 0 ≤ b a s)
    (hd : ∀ a s, s ∈ Ioo 0 T →
      HasDerivAt (fun r => u r (X r a).val) (dz a s) s)
    (hA : ∀ a s, s ∈ Ioo 0 T → Integrable (A a s) μ)
    (hAv : ∀ a s, s ∈ Ioo 0 T →
      Integrable (fun y => A a s y * u s y.val) μ)
    (hApos : ∀ a s, s ∈ Ioo 0 T → ∀ᵐ y ∂μ, 0 ≤ A a s y)
    (hmass : ∀ a s, s ∈ Ioo 0 T → (∫ y, A a s y ∂μ) ≤ C)
    (heq : ∀ a s, s ∈ Ioo 0 T →
      dz a s + b a s * u s (X s a).val = ∫ y, A a s y * u s y.val ∂μ) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x j * u t x := by
  let H : Set E := {x | 0 < x j}
  letI : Nonempty H := (EAS.HalfSpaceBoundary.positive_halfspace_nonempty j).to_subtype
  let m : ℝ → ℝ := fun t => sInf (u t '' H)
  have hm (t : ℝ) (_ht : t ∈ Icc 0 T) :
      m t = sInf (Set.range (fun x : H => u t x.val)) := by
    dsimp only [m]
    rw [Set.image_eq_range]
  have hb (t : ℝ) (_ht : t ∈ Icc 0 T) :
      BddBelow (Set.range (fun x : H => u t x.val)) := by
    rw [← Set.image_eq_range]
    exact ((u t).isBounded_image H).bddBelow
  have hmc : ContinuousOn m (Icc 0 T) :=
    EAS.HalfSpaceInfimum.infimum_image_continuousOn H
      (EAS.HalfSpaceBoundary.positive_halfspace_nonempty j) hu
  have hm0 (t : ℝ) (ht : t ∈ Icc 0 T) : m t ≤ 0 :=
    EAS.HalfSpaceBoundary.infimum_nonpos_of_odd_coordinate j (u t)
      (hodd t ht) (u t).continuous.continuousAt ((u t).isBounded_image H).bddBelow
  have hinit' (a : H) : 0 ≤ u 0 (X 0 a).val := by
    have hp := (X 0 a).property
    have hi := hinit (X 0 a).val
    nlinarith
  have hsign := EAS.HalfSpaceDifferentialSign.sign_of_reflected_equation
    (H := H) (μ := μ) (fun t (x : H) => u t x.val) X dz b A m
    hC hm hb hmc hm0 honto hinit' hz hbc hbpos hd hA hAv hApos hmass heq
  intro t ht
  apply EAS.OutwardProduct.coordinate_mul_velocity_nonneg
    (EAS.reflectCoord j) (fun x : E => x j) (u t)
  · intro x
    simp
  · exact hodd t ht
  · intro x hx
    exact hsign t ht ⟨x, hx⟩

end EAS.HalfSpaceOutwardSign

#print axioms EAS.HalfSpaceOutwardSign.outward_sign_of_reflected_equation
