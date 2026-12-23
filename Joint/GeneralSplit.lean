import GeneralLow
open MeasureTheory FourierTransform SobolevSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace Convolution
namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The three frequency estimates, componentwise. The cutoff need not be
even, so we retain the full complex output. The constants precede the data. -/
theorem frequency_decomposition {n : ℕ} [NeZero n] (k : ℕ)
    (χ : Point n → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) χ) (hp : HasCompactSupport χ)
    (hone : ∀ᶠ ξ in nhds (0 : Point n), χ ξ = 1) :
    let S := hp.toSchwartzMap hs
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (v : Fin n → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ j, VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) →
      ∃ V : H^{(k : ℝ)}(ℝ^n),
        BesselPotentialSpace.toDistr V =
          ((u - lowCutoffClass S u : Lp ℂ ∞ volume) : 𝓢'(Point n, ℂ)) ∧
        ‖V‖ ≤ B * ∑ j : Fin n, ‖v j‖) ∧
    (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (a : List (Fin n)), a.length = m → ∀ x,
        ‖PDE.iteratedPartialDeriv a (lowC S u) x‖ ≤ B * ‖u‖) ∧
    (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ∞ (volume : Measure (Point n)))
      (g : Fin n → Lp ℂ ∞ (volume : Measure (Point n))),
      (∀ i, VectorValued.HasWeakDerivativeOn ⊤ [i] u (g i)) →
      ∀ a : List (Fin n), a.length = m+1 → ∀ x,
        ‖PDE.iteratedPartialDeriv a (lowC S u) x‖ ≤ B * ∑ i, ‖g i‖) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hone
  let S := hp.toSchwartzMap hs
  have he (ξ : Point n) (hξ : ‖ξ‖ < r) : S ξ = 1 :=
    h (show ξ ∈ Metric.ball (0 : Point n) r by simpa using hξ)
  exact ⟨general_high_pass S hr he k, lowC_words S, lowC_gradient S⟩

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.frequency_decomposition
