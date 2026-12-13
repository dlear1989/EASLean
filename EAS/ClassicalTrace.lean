import EAS.ClassicalSpatialBounds

namespace EAS.ClassicalTrace

open scoped NNReal

noncomputable def trace {d : ℕ} (D : OriginSpace d →L[ℝ] OriginSpace d) : ℝ :=
  ∑ j : Fin (d + 1), (D (EuclideanSpace.single j 1)) j

theorem sub {d : ℕ} (A B : OriginSpace d →L[ℝ] OriginSpace d) :
    trace (A - B) = trace A - trace B := by
  simp only [trace, ContinuousLinearMap.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]

/-- The dimensional trace bound needed in transport estimates. -/
theorem abs_le {d : ℕ} (D : OriginSpace d →L[ℝ] OriginSpace d) :
    |trace D| ≤ ((d : ℝ) + 1) * ‖D‖ := by
  calc
    _ ≤ ∑ j : Fin (d + 1), |(D (EuclideanSpace.single j 1)) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (d + 1), ‖D‖ :=
      Finset.sum_le_sum (fun j _ => EAS.ClassicalSpatialBounds.derivative_component_bound D j j)
    _ = _ := by simp

/-- Pointwise bound for the density-difference transport source. The
spatial derivative of the reference density stays explicit for L1 control. -/
theorem density_source_bound {d : ℕ} (r₁ r₀ : ℝ)
    (Dr₀ : OriginSpace d →L[ℝ] ℝ) (u₁ u₀ : OriginSpace d)
    (Du₁ Du₀ : OriginSpace d →L[ℝ] OriginSpace d) :
    |-(r₁ - r₀) * trace Du₁ - Dr₀ (u₁ - u₀) - r₀ * (trace Du₁ - trace Du₀)| ≤
      ((d : ℝ) + 1) * ‖Du₁‖ * |r₁ - r₀| + ‖Dr₀‖ * ‖u₁ - u₀‖ +
        |r₀| * ((d : ℝ) + 1) * ‖Du₁ - Du₀‖ := by
  have hd : |Dr₀ (u₁ - u₀)| ≤ ‖Dr₀‖ * ‖u₁ - u₀‖ := by
    simpa only [Real.norm_eq_abs] using Dr₀.le_opNorm (u₁ - u₀)
  calc
    _ ≤ |-(r₁ - r₀) * trace Du₁ - Dr₀ (u₁ - u₀)| + |r₀ * (trace Du₁ - trace Du₀)| := abs_sub _ _
    _ ≤ (|-(r₁ - r₀) * trace Du₁| + |Dr₀ (u₁ - u₀)|) + |r₀ * (trace Du₁ - trace Du₀)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ = |r₁ - r₀| * |trace Du₁| + |Dr₀ (u₁ - u₀)| + |r₀| * |trace (Du₁ - Du₀)| := by
      rw [sub]
      simp only [abs_mul, abs_neg]
    _ ≤ |r₁ - r₀| * (((d : ℝ) + 1) * ‖Du₁‖) + ‖Dr₀‖ * ‖u₁ - u₀‖ +
        |r₀| * (((d : ℝ) + 1) * ‖Du₁ - Du₀‖) := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (abs_le Du₁) (abs_nonneg _)) hd)
        (mul_le_mul_of_nonneg_left (abs_le (Du₁ - Du₀)) (abs_nonneg _))
    _ = _ := by ring

end EAS.ClassicalTrace

#print axioms EAS.ClassicalTrace.density_source_bound
