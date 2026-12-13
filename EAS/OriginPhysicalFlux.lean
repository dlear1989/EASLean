import EAS.OriginFluxBound
import EAS.OriginTimeBounds

namespace EAS.OriginPhysicalFlux

open MeasureTheory Set
open scoped NNReal BigOperators RealInnerProductSpace

noncomputable def flux {d : ℕ} (σ : ℝ)
    (ρ : ℝ → OriginSpace d → ℝ) (u : ℝ → OriginSpace d → OriginSpace d)
    (p : ℝ × OriginSpace d) : ℝ :=
  -σ * ∑ j : Fin (d + 1), EAS.OriginFluxBound.term j σ (ρ p.1) (u p.1) p.2

theorem term_measurable {d : ℕ} (j : Fin (d + 1)) (σ : ℝ)
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hρ : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hu : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2)) :
    Measurable (fun p : ℝ × OriginSpace d => EAS.OriginFluxBound.term j σ (ρ p.1) (u p.1) p.2) := by
  have hc : Continuous (fun y : OriginSpace d => (y j : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  apply Measurable.div
  · exact ((hc.measurable.comp measurable_snd).mul (hc.measurable.comp hu)).mul hρ
  · fun_prop

/-- The Euclidean dot-product form of the physical density flux. -/
theorem flux_eq {d : ℕ} (σ : ℝ) (ρ : ℝ → OriginSpace d → ℝ)
    (u : ℝ → OriginSpace d → OriginSpace d) (s : ℝ) (y : OriginSpace d) :
    flux σ ρ u (s, y) = -σ * ⟪y, u s y⟫ * ρ s y / ‖y‖ ^ (σ + 2) := by
  have hinner : ⟪y, u s y⟫ = ∑ j : Fin (d + 1), y j * (u s y) j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  simp only [flux, EAS.OriginFluxBound.term, ← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- Uniform classical spatial bounds imply absolute integrability of the
actual main flux on the time-space cylinder. -/
theorem integrable {d : ℕ} {σ t M N : ℝ} {K : ℝ≥0}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2))
    (hρ : ∀ s ∈ Icc 0 t, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 t, ∀ y, |ρ s y| ≤ M)
    (hN : ∀ s ∈ Icc 0 t, (∫ y, |ρ s y|) ≤ N)
    (hu : ∀ s ∈ Icc 0 t, LipschitzWith K (u s))
    (hu0 : ∀ s ∈ Icc 0 t, u s 0 = 0) :
    Integrable (flux σ ρ u) ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hi (j : Fin (d + 1)) : Integrable
      (fun p : ℝ × OriginSpace d => EAS.OriginFluxBound.term j σ (ρ p.1) (u p.1) p.2)
      ((volume.restrict (Ioc 0 t)).prod volume) := by
    apply EAS.OriginTimeBounds.spacetime_integrable
      (C := (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + N)) ht
      (term_measurable j σ hρm hum).stronglyMeasurable
    · intro s hs
      exact (EAS.OriginFluxBound.integral_abs_bound j hσ hdim
        (hρ s hs) (hM s hs) (hu s hs) (hu0 s hs)).1
    · intro s hs
      exact (EAS.OriginFluxBound.integral_abs_bound j hσ hdim
        (hρ s hs) (hM s hs) (hu s hs) (hu0 s hs)).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (hN s hs)) K.coe_nonneg)
  exact (integrable_finsetSum _ (fun j _ => hi j)).const_mul (-σ)

end EAS.OriginPhysicalFlux

#print axioms EAS.OriginPhysicalFlux.integrable
