import EAS.ClassicalContinuityTime

namespace EAS.ClassicalContinuityWeak

open MeasureTheory Set
open scoped ContDiff

/-- The classical continuity equation implies its time-integrated weak
form. Spatial integration by parts and the time/space interchange are
proved here, with compact tests and classical local regularity. -/
theorem tested_of_classical {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ρ : ℝ → OriginSpace d → ℝ) (u : ℝ → OriginSpace d → OriginSpace d)
    (g : ℝ × OriginSpace d → ℝ)
    (hρx : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (ρ s))
    (hux : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (u s))
    (hρt : ∀ y, ContinuousOn (fun s => ρ s y) (Icc 0 T))
    (hdt : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun r => ρ r y) (g (s, y)) s)
    (hgm : Measurable g)
    (hgc : ContinuousOn g ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))))
    (hPDE : ∀ s ∈ Icc 0 T, ∀ y, g (s, y) =
      -∑ j : Fin (d + 1), fderiv ℝ (fun z => ρ s z * (u s z) j) y
        (EuclideanSpace.single j 1)) :
    EAS.OriginWeakDensity.TestedContinuity T ρ u := by
  intro ψ hpsiSmooth hc
  have hψ : ContDiff ℝ 1 ψ := hpsiSmooth.of_le (by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hi0 : Integrable (fun y => ψ y * ρ 0 y) :=
    (hψ.continuous.mul (hρx 0 h0).continuous).integrable_of_hasCompactSupport hc.mul_right
  have hiT : Integrable (fun y => ψ y * ρ T y) :=
    (hψ.continuous.mul (hρx T hTmem).continuous).integrable_of_hasCompactSupport hc.mul_right
  have hF := EAS.ClassicalContinuityTime.test_spacetime_integrable hT ψ g hψ.continuous hc hgm hgc
  have hFTC (y : OriginSpace d) : ∫ s in (0 : ℝ)..T, g (s, y) = ρ T y - ρ 0 y := by
    have hgs : ContinuousOn (fun s => g (s, y)) (Icc 0 T) :=
      hgc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ _⟩)
    have hgi : IntervalIntegrable (fun s => g (s, y)) volume 0 T :=
      (by simpa only [uIcc_of_le hT] using hgs :
        ContinuousOn (fun s => g (s, y)) (uIcc 0 T)).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hρt y)
      (fun s hs => hdt s hs y) hgi
  have hswap : (∫ y, ∫ s in (0 : ℝ)..T, ψ y * g (s, y)) =
      ∫ s in (0 : ℝ)..T, ∫ y, ψ y * g (s, y) := by
    simp only [intervalIntegral.integral_of_le hT]
    exact (integral_integral_swap hF).symm
  have hspace (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ y, ψ y * g (s, y)) = ∫ y, fderiv ℝ ψ y (u s y) * ρ s y := by
    have heq : (fun y => ψ y * g (s, y)) = fun y =>
        -(ψ y * ∑ j : Fin (d + 1), fderiv ℝ (fun z => ρ s z * (u s z) j) y
          (EuclideanSpace.single j 1)) := by
      funext y
      rw [hPDE s hs y, mul_neg]
    rw [heq, integral_neg, EAS.ClassicalContinuitySpatial.test_density_flux
      ψ (ρ s) (u s) hψ hc (hρx s hs) (hux s hs), neg_neg]
  calc
    _ = ∫ y, (ψ y * ρ T y - ψ y * ρ 0 y) := (integral_sub hiT hi0).symm
    _ = ∫ y, ∫ s in (0 : ℝ)..T, ψ y * g (s, y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [intervalIntegral.integral_const_mul, hFTC y]
      ring
    _ = ∫ s in (0 : ℝ)..T, ∫ y, ψ y * g (s, y) := hswap
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hT] at hs
      exact hspace s hs

end EAS.ClassicalContinuityWeak

#print axioms EAS.ClassicalContinuityWeak.tested_of_classical
