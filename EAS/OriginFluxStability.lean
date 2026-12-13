import EAS.OriginFluxBound

namespace EAS.OriginFluxStability

open MeasureTheory
open scoped NNReal

/-- Absolute coordinate-flux bound with an explicit convolution constant. -/
theorem abs_bound {d : ℕ} {σ M : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) :
    |EAS.OriginAssembly.coordinateFlux σ ρ u j| ≤
      (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
  have h := EAS.OriginFluxBound.integral_abs_bound j hσ hdim hρ hM hu hu0
  have hn : |∫ y, EAS.OriginFluxBound.term j σ ρ u y| ≤
      ∫ y, |EAS.OriginFluxBound.term j σ ρ u y| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (EAS.OriginFluxBound.term j σ ρ u)
  exact hn.trans h.2

/-- Quantitative continuity of the singular origin flux. Density is
controlled in L1 and L∞; velocity increments are controlled in the
Lipschitz seminorm and vanish at the origin. -/
theorem sub_bound {d : ℕ} {σ M₁ M₀ MD : ℝ} {K₁ K₀ KD : ℝ≥0}
    {ρ₁ ρ₀ : OriginSpace d → ℝ} {u₁ u₀ : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₁ : Integrable ρ₁) (hρ₀ : Integrable ρ₀)
    (hM₁ : ∀ y, |ρ₁ y| ≤ M₁) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (hMD : ∀ y, |ρ₁ y - ρ₀ y| ≤ MD)
    (hu₁ : LipschitzWith K₁ u₁) (hu₀ : LipschitzWith K₀ u₀)
    (huD : LipschitzWith KD (fun y => u₁ y - u₀ y))
    (hz₁ : u₁ 0 = 0) (hz₀ : u₀ 0 = 0) :
    |EAS.OriginAssembly.coordinateFlux σ ρ₁ u₁ j -
      EAS.OriginAssembly.coordinateFlux σ ρ₀ u₀ j| ≤
      (K₁ : ℝ) * (MD * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₁ y - ρ₀ y|) +
      (KD : ℝ) * (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|) := by
  have hDρ : Integrable (fun y => ρ₁ y - ρ₀ y) := hρ₁.sub hρ₀
  have hzD : u₁ 0 - u₀ 0 = 0 := by rw [hz₁, hz₀, sub_self]
  have h1 := (EAS.OriginFluxBound.integral_abs_bound j hσ hdim hρ₁ hM₁ hu₁ hz₁).1
  have h0 := (EAS.OriginFluxBound.integral_abs_bound j hσ hdim hρ₀ hM₀ hu₀ hz₀).1
  have hD := (EAS.OriginFluxBound.integral_abs_bound j hσ hdim hDρ hMD hu₁ hz₁).1
  have hV := (EAS.OriginFluxBound.integral_abs_bound j hσ hdim hρ₀ hM₀ huD hzD).1
  have heq : (fun y => EAS.OriginFluxBound.term j σ ρ₁ u₁ y -
      EAS.OriginFluxBound.term j σ ρ₀ u₀ y) = fun y =>
      EAS.OriginFluxBound.term j σ (fun y => ρ₁ y - ρ₀ y) u₁ y +
      EAS.OriginFluxBound.term j σ ρ₀ (fun y => u₁ y - u₀ y) y := by
    funext y
    dsimp only [EAS.OriginFluxBound.term, PiLp.sub_apply]
    ring
  have hs := integral_sub h1 h0
  have ha := integral_add hD hV
  have hflux : EAS.OriginAssembly.coordinateFlux σ ρ₁ u₁ j -
      EAS.OriginAssembly.coordinateFlux σ ρ₀ u₀ j =
      EAS.OriginAssembly.coordinateFlux σ (fun y => ρ₁ y - ρ₀ y) u₁ j +
      EAS.OriginAssembly.coordinateFlux σ ρ₀ (fun y => u₁ y - u₀ y) j := by
    change (∫ y, EAS.OriginFluxBound.term j σ ρ₁ u₁ y) -
      (∫ y, EAS.OriginFluxBound.term j σ ρ₀ u₀ y) = _
    rw [← hs, heq, ha]
    rfl
  rw [hflux]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_bound j hσ hdim hDρ hMD hu₁ hz₁)
    (abs_bound j hσ hdim hρ₀ hM₀ huD hzD))

end EAS.OriginFluxStability

#print axioms EAS.OriginFluxStability.sub_bound
