import EAS.ClassicalDensitySource

namespace EAS.ClassicalContinuity

open MeasureTheory Set
open scoped NNReal ContDiff BoundedContinuousFunction

/-- The classical density equation, with its source written using the
actual spatial derivatives, supplies every weak density equation used
by the origin comparison. No integrated equation is assumed. -/
theorem tested_on {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hDρc : ContinuousOn Dρ (Icc 0 T))
    (huc : ContinuousOn u (Icc 0 T)) (hDuc : ContinuousOn Du (Icc 0 T))
    (hDρ : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (ρ s) (Dρ s y) y)
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hPDE : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun z => ρ z y)
      (EAS.ClassicalDensitySource.source ρ Dρ u Du (s, y)) s) :
    ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r (fun s => ρ s) (fun s => u s) := by
  let clamp : ℝ → ℝ := fun s => (projIcc 0 T hT s : ℝ)
  let g : ℝ × OriginSpace d → ℝ := fun p =>
    EAS.ClassicalDensitySource.source ρ Dρ u Du (clamp p.1, p.2)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hgc : Continuous g :=
    (EAS.ClassicalDensitySource.continuousOn_source ρ Dρ u Du hρc hDρc huc hDuc).comp_continuous
      ((hclamp.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨(projIcc 0 T hT p.1).property, mem_univ _⟩)
  have hgeq (s : ℝ) (hs : s ∈ Icc 0 T) (y : OriginSpace d) :
      g (s, y) = EAS.ClassicalDensitySource.source ρ Dρ u Du (s, y) := by
    simp only [g, clamp, projIcc_of_mem hT hs]
  have hρx (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiff ℝ 1 (ρ s) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨Dρ s, (Dρ s).continuous, hDρ s hs⟩
  have hux (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiff ℝ 1 (u s) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨Du s, (Du s).continuous, hDu s hs⟩
  intro r hr
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans hr.2⟩
  apply EAS.ClassicalContinuityWeak.tested_of_classical hr.1
    (fun s => ρ s) (fun s => u s) g
    (fun s hs => hρx s (hsub hs)) (fun s hs => hux s (hsub hs))
  · intro y
    exact ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp_continuousOn hρc).mono hsub
  · intro s hs y
    rw [hgeq s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y]
    exact hPDE s ⟨hs.1, hs.2.trans_le hr.2⟩ y
  · exact hgc.measurable
  · exact hgc.continuousOn
  · intro s hs y
    have hsT := hsub hs
    rw [hgeq s hsT y, EAS.ClassicalDensitySource.divergence_eq
      (ρ s) (Dρ s) (u s) (Du s) (hDρ s hsT) (hDu s hsT)]
    dsimp only [EAS.ClassicalDensitySource.source]
    ring

end EAS.ClassicalContinuity

#print axioms EAS.ClassicalContinuity.tested_on
