import EAS.AlignmentGradientBound

namespace EAS.OriginSourceLipschitz

open scoped NNReal BigOperators

/-- Bounded Lipschitz velocity and gradient components control the
convection term on the first coordinate axis. -/
theorem convection_lipschitz {d : ℕ}
    (U V : Fin (d + 1) → ℝ → ℝ)
    (KU KV MU MV : Fin (d + 1) → ℝ≥0)
    (hU : ∀ k, LipschitzWith (KU k) (U k))
    (hV : ∀ k, LipschitzWith (KV k) (V k))
    (hUb : ∀ k s, |U k s| ≤ (MU k : ℝ))
    (hVb : ∀ k s, |V k s| ≤ (MV k : ℝ)) :
    LipschitzWith (∑ k : Fin (d + 1), (MU k * KV k + MV k * KU k))
      (fun s => ∑ k : Fin (d + 1), U k s * V k s) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin (d + 1), |U k s * V k s - U k t * V k t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (d + 1), ((MU k : ℝ) * (KV k : ℝ) + (MV k : ℝ) * (KU k : ℝ)) * dist s t := by
      apply Finset.sum_le_sum
      intro k _
      have hUd : |U k s - U k t| ≤ (KU k : ℝ) * dist s t := by
        simpa only [Real.dist_eq] using (hU k).dist_le_mul s t
      have hVd : |V k s - V k t| ≤ (KV k : ℝ) * dist s t := by
        simpa only [Real.dist_eq] using (hV k).dist_le_mul s t
      rw [show U k s * V k s - U k t * V k t =
        U k s * (V k s - V k t) + (U k s - U k t) * V k t by ring]
      calc
        _ ≤ |U k s * (V k s - V k t)| + |(U k s - U k t) * V k t| := abs_add_le _ _
        _ = |U k s| * |V k s - V k t| + |U k s - U k t| * |V k t| := by rw [abs_mul, abs_mul]
        _ ≤ (MU k : ℝ) * ((KV k : ℝ) * dist s t) + ((KU k : ℝ) * dist s t) * (MV k : ℝ) :=
          add_le_add (mul_le_mul (hUb k s) hVd (abs_nonneg _) (MU k).coe_nonneg)
            (mul_le_mul hUd (hVb k t) (abs_nonneg _) (by positivity))
        _ = _ := by ring
    _ = _ := by
      simp only [NNReal.coe_sum, NNReal.coe_add, NNReal.coe_mul, Finset.sum_mul]

/-- Combine the proved singular alignment Lipschitz estimate with the
bounded-product convection estimate, as required by the origin assembly. -/
theorem source_lipschitz {d : ℕ} (A : ℝ → ℝ) (KA : ℝ≥0)
    (U V : Fin (d + 1) → ℝ → ℝ)
    (KU KV MU MV : Fin (d + 1) → ℝ≥0)
    (hA : LipschitzWith KA A)
    (hU : ∀ k, LipschitzWith (KU k) (U k))
    (hV : ∀ k, LipschitzWith (KV k) (V k))
    (hUb : ∀ k s, |U k s| ≤ (MU k : ℝ))
    (hVb : ∀ k s, |V k s| ≤ (MV k : ℝ)) :
    LipschitzWith (KA + ∑ k : Fin (d + 1), (MU k * KV k + MV k * KU k))
      (fun s => A s - ∑ k : Fin (d + 1), U k s * V k s) :=
  hA.sub (convection_lipschitz U V KU KV MU MV hU hV hUb hVb)

end EAS.OriginSourceLipschitz

#print axioms EAS.OriginSourceLipschitz.convection_lipschitz
#print axioms EAS.OriginSourceLipschitz.source_lipschitz
