import EAS.ClassicalDensityDifference

namespace EAS.ClassicalDensityDifferenceIntegral

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (p : ℝ × OriginSpace d) : ℝ :=
  -((EAS.ClassicalDensityCharacteristics.density sol₁ p.1 p.2 -
      EAS.ClassicalDensityCharacteristics.density sol₀ p.1 p.2) *
      EAS.ClassicalDensityCharacteristics.divergence sol₁ p.1 p.2) -
    EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv p.1 p.2
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ p.1 p.2 -
        EAS.ClassicalDensityCharacteristics.velocity sol₀ p.1 p.2) -
    EAS.ClassicalDensityCharacteristics.density sol₀ p.1 p.2 *
      (EAS.ClassicalDensityCharacteristics.divergence sol₁ p.1 p.2 -
        EAS.ClassicalDensityCharacteristics.divergence sol₀ p.1 p.2)

/-- The density difference source has the genuine joint continuity needed
for integration along a moving characteristic. -/
theorem continuousOn_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ) :
    ContinuousOn (source sol₁ sol₀) ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  have hr (sol : EAS.ClassicalInterval.Solution d T hT σ) :=
    EAS.ClassicalDensitySource.eval_continuousOn (T := T)
      (EAS.ClassicalDensityCharacteristics.density sol)
      (EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous).continuousOn
  have hu (sol : EAS.ClassicalInterval.Solution d T hT σ) :=
    EAS.ClassicalDensitySource.eval_continuousOn (T := T)
      (EAS.ClassicalDensityCharacteristics.velocity sol)
      (EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous).continuousOn
  have hdρ := EAS.ClassicalDensitySource.eval_continuousOn (T := T)
    (EAS.ClassicalInterval.extend hT sol₀.fields.densityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.densityDeriv_continuous).continuousOn
  have hdiv (sol : EAS.ClassicalInterval.Solution d T hT σ) :
      ContinuousOn (fun p : ℝ × OriginSpace d =>
        EAS.ClassicalDensityCharacteristics.divergence sol p.1 p.2)
        ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
    have hd := EAS.ClassicalDensitySource.eval_continuousOn (T := T)
      (EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv)
      (EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous).continuousOn
    apply continuousOn_finsetSum
    intro j _
    exact (EuclideanSpace.proj j).continuous.comp_continuousOn (hd.clm_apply continuousOn_const)
  exact ((((hr sol₁).sub (hr sol₀)).mul (hdiv sol₁)).neg.sub
    (hdρ.clm_apply ((hu sol₁).sub (hu sol₀)))).sub ((hr sol₀).mul ((hdiv sol₁).sub (hdiv sol₀)))

/-- The actual density difference satisfies the integrated transport
identity on the first solution's characteristics, including endpoints. -/
theorem integral_identity {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (γ : ℝ → OriginSpace d) (hγc : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ s ∈ Ioo 0 T, HasDerivAt γ
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ s (γ s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    EAS.ClassicalDensityCharacteristics.density sol₁ t (γ t) -
      EAS.ClassicalDensityCharacteristics.density sol₀ t (γ t) =
    (EAS.ClassicalDensityCharacteristics.density sol₁ 0 (γ 0) -
      EAS.ClassicalDensityCharacteristics.density sol₀ 0 (γ 0)) +
      ∫ s in (0 : ℝ)..t, source sol₁ sol₀ (s, γ s) := by
  have hc (sol : EAS.ClassicalInterval.Solution d T hT σ) :
      ContinuousOn (fun s => EAS.ClassicalDensityCharacteristics.density sol s (γ s)) (Icc 0 T) :=
    continuous_eval.comp_continuousOn
      ((EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous).continuousOn.prodMk hγc)
  have hs : ContinuousOn (fun s => source sol₁ sol₀ (s, γ s)) (Icc 0 T) :=
    (continuousOn_source sol₁ sol₀).comp (continuousOn_id.prodMk hγc)
      (fun s hs => ⟨hs, mem_univ _⟩)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun s => source sol₁ sol₀ (s, γ s)) volume 0 t :=
    (hs.mono (by rw [uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((hc sol₁).sub (hc sol₀)).mono hsub)
    (fun s hs => EAS.ClassicalDensityDifference.along_characteristic sol₁ sol₀ γ
      ⟨hs.1, hs.2.trans_le ht.2⟩ (hγd s ⟨hs.1, hs.2.trans_le ht.2⟩)) hi
  change (∫ s in (0 : ℝ)..t, source sol₁ sol₀ (s, γ s)) =
    (EAS.ClassicalDensityCharacteristics.density sol₁ t (γ t) -
      EAS.ClassicalDensityCharacteristics.density sol₀ t (γ t)) -
    (EAS.ClassicalDensityCharacteristics.density sol₁ 0 (γ 0) -
      EAS.ClassicalDensityCharacteristics.density sol₀ 0 (γ 0)) at h
  linarith

end EAS.ClassicalDensityDifferenceIntegral

#print axioms EAS.ClassicalDensityDifferenceIntegral.integral_identity
