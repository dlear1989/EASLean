import EAS.Reflection

namespace EAS

variable {n : ℕ}

private abbrev ParitySpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Reflection covariance and uniqueness are the PDE inputs. -/
theorem parity_from_uniqueness (j : Fin n) (T : ℝ)
    (Sol : (ℝ → ParitySpace n → ℝ) → (ℝ → ParitySpace n → ParitySpace n) → Prop)
    (ρ : ℝ → ParitySpace n → ℝ) (u : ℝ → ParitySpace n → ParitySpace n)
    (hsol : Sol ρ u)
    (hcov : ∀ r v, Sol r v →
      Sol (fun t x => r t (reflectCoord j x))
          (fun t x => reflectCoord j (v t (reflectCoord j x))))
    (huniq : ∀ r v, Sol r v → r 0 = ρ 0 → v 0 = u 0 →
      ∀ t ∈ Set.Icc 0 T, r t = ρ t ∧ v t = u t)
    (hr : ∀ x, ρ 0 (reflectCoord j x) = ρ 0 x)
    (hu : ∀ x, u 0 (reflectCoord j x) = reflectCoord j (u 0 x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      ρ t (reflectCoord j x) = ρ t x ∧
      u t (reflectCoord j x) = reflectCoord j (u t x) := by
  intro t ht x
  have hv : (fun y => reflectCoord j (u 0 (reflectCoord j y))) = u 0 := by
    funext y
    rw [hu y, reflectCoord_twice]
  obtain ⟨h1, h2⟩ := huniq _ _ (hcov ρ u hsol) (funext hr) hv t ht
  refine ⟨congrFun h1 x, ?_⟩
  have he : reflectCoord j (u t (reflectCoord j x)) = u t x := congrFun h2 x
  rw [← he, reflectCoord_twice]

theorem reflection_boundary_zero (j : Fin n) {v : ParitySpace n → ParitySpace n}
    (hv : ∀ x, v (reflectCoord j x) = reflectCoord j (v x))
    {x : ParitySpace n} (hx : x j = 0) : v x j = 0 := by
  have hfix : reflectCoord j x = x := by
    ext i
    by_cases h : i = j <;> simp [h, hx]
  have h := hv x
  rw [hfix] at h
  have he : v x j = reflectCoord j (v x) j := congrArg (fun z : ParitySpace n => z j) h
  rw [reflectCoord_apply, if_pos rfl] at he
  linarith

theorem reflection_origin_zero {v : ParitySpace n → ParitySpace n}
    (hv : ∀ j x, v (reflectCoord j x) = reflectCoord j (v x)) : v 0 = 0 := by
  ext j
  exact reflection_boundary_zero j (hv j) (x := 0) (by simp)

end EAS
