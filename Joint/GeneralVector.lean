import GeneralInteger
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n : ℕ} [NeZero n]

/-- Vector fields with the maximum norm on the component spaces.
The high part is an integer weak derivative graph, including its base. -/
theorem vector_frequency_decomposition (k : ℕ)
    (χ : Point n → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) χ) (hp : HasCompactSupport χ)
    (hone : ∀ᶠ ξ in nhds (0 : Point n), χ ξ = 1) :
    let S := hp.toSchwartzMap hs
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → Lp ℂ ∞ (volume : Measure (Point n)))
      (v : Fin n → Fin n → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ l j, VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) (u l) (v j l)) →
      ∃ V : Fin n → ComplexWkSpaceOn n k Set.univ,
        (∀ l, BesselPotentialSpace.toDistr (ofComplexWkSpace (V l)) =
          ((u l - lowCutoffClass S (u l) : Lp ℂ ∞ volume) : 𝓢'(Point n, ℂ))) ∧
        ‖V‖ ≤ C * ∑ j, ‖v j‖) ∧
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → Lp ℂ ∞ (volume : Measure (Point n)))
      (a : List (Fin n)), a.length = m → ∀ x,
        ‖fun l => PDE.iteratedPartialDeriv a (lowC S (u l)) x‖ ≤ C * ‖u‖) ∧
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ l i, VectorValued.HasWeakDerivativeOn ⊤ [i] (u l) (g i l)) →
      ∀ a : List (Fin n), a.length = m+1 → ∀ x,
        ‖fun l => PDE.iteratedPartialDeriv a (lowC S (u l)) x‖ ≤ C * ∑ i, ‖g i‖) := by
  obtain ⟨⟨B,hB,high⟩,low,grad⟩ := frequency_decomposition k χ hs hp hone
  refine ⟨?_,?_,?_⟩
  · have hc : 0 ≤ 2 * toWkpSpaceNormBound n k :=
      mul_nonneg (by norm_num) toWkpSpaceNormBound_nonneg
    refine ⟨2 * toWkpSpaceNormBound n k * B, mul_nonneg hc hB, fun u v hv => ?_⟩
    choose V he hV using fun l => high (u l) (fun j => v j l) (hv l)
    refine ⟨fun l => toComplexWkSpace (V l), fun l => ?_, ?_⟩
    · simpa only [ofComplexWkSpace_toComplexWkSpace] using he l
    rw [mul_assoc]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (by positivity))).mpr
    intro l
    exact (integer_norm_comparison (V l)).1.trans (mul_le_mul_of_nonneg_left
      ((hV l).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => norm_le_pi_norm (v j) l) hB)) hc)
  · intro m
    obtain ⟨C,hC,h⟩ := low m
    refine ⟨C,hC,fun u a ha x => ?_⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l =>
      (h (u l) a ha x).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u l) hC)
  · intro m
    obtain ⟨C,hC,h⟩ := grad m
    refine ⟨C,hC,fun u g hg a ha x => ?_⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l =>
      (h (u l) (fun i => g i l) (hg l) a ha x).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => norm_le_pi_norm (g i) l) hC)
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.vector_frequency_decomposition
