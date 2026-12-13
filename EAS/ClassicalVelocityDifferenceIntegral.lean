import EAS.ClassicalVelocityDifference
import EAS.ClassicalDensitySourceL1

namespace EAS.ClassicalVelocityDifferenceIntegral

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (k : Fin (d + 1)) (p : ℝ × OriginSpace d) : ℝ :=
  EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₁ p.1)
      (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₁ p.1)) p.2 -
    EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol₀ p.1)
      (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol₀ p.1)) p.2 -
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv p.1 p.2
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ p.1 p.2 -
        EAS.ClassicalDensityCharacteristics.velocity sol₀ p.1 p.2)) k

/-- The actual singular alignment component is jointly continuous on
the compact time cylinder. -/
theorem continuousOn_alignment {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (k : Fin (d + 1)) :
    ContinuousOn (fun p : ℝ × OriginSpace d =>
      EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol p.1)
        (EAS.AlignmentTime.component k (EAS.ClassicalDensityCharacteristics.velocity sol p.1)) p.2)
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  have hr := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have hu := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hv := ((EuclideanSpace.proj (𝕜 := ℝ) k).compLeftContinuousBounded (OriginSpace d)).continuous.comp hu
  apply EAS.AlignmentMoving.continuousOn_joint hσ hdim _ _
    (fun s _ => (EAS.ClassicalDensitySourceL1.density sol).integrable s) hr.continuousOn hv.continuousOn
  intro s _
  simpa only [Real.norm_eq_abs] using
    ((EAS.ClassicalDensitySourceL1.density sol).tendsto s).mono_left nhdsWithin_le_nhds

theorem continuousOn_source {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (k : Fin (d + 1)) :
    ContinuousOn (source sol₁ sol₀ k) ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  have hu (sol : EAS.ClassicalInterval.Solution d T hT σ) :=
    EAS.ClassicalDensitySource.eval_continuousOn (T := T)
      (EAS.ClassicalDensityCharacteristics.velocity sol)
      (EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous).continuousOn
  have hd := EAS.ClassicalDensitySource.eval_continuousOn (T := T)
    (EAS.ClassicalInterval.extend hT sol₀.fields.velocityDeriv)
    (EAS.ClassicalInterval.extend_continuous hT sol₀.fields.velocityDeriv_continuous).continuousOn
  exact ((continuousOn_alignment sol₁ hσ hdim k).sub
    (continuousOn_alignment sol₀ hσ hdim k)).sub
    ((EuclideanSpace.proj k).continuous.comp_continuousOn (hd.clm_apply ((hu sol₁).sub (hu sol₀))))

/-- Integrated velocity difference along an actual characteristic of the
first solution, including both endpoints. -/
theorem integral_identity {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol₁ sol₀ : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (k : Fin (d + 1))
    (γ : ℝ → OriginSpace d) (hγc : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ s ∈ Ioo 0 T, HasDerivAt γ
      (EAS.ClassicalDensityCharacteristics.velocity sol₁ s (γ s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (EAS.ClassicalDensityCharacteristics.velocity sol₁ t (γ t)) k -
      (EAS.ClassicalDensityCharacteristics.velocity sol₀ t (γ t)) k =
    ((EAS.ClassicalDensityCharacteristics.velocity sol₁ 0 (γ 0)) k -
      (EAS.ClassicalDensityCharacteristics.velocity sol₀ 0 (γ 0)) k) +
      ∫ s in (0 : ℝ)..t, source sol₁ sol₀ k (s, γ s) := by
  have hc (sol : EAS.ClassicalInterval.Solution d T hT σ) :
      ContinuousOn (fun s => (EAS.ClassicalDensityCharacteristics.velocity sol s (γ s)) k) (Icc 0 T) :=
    (EuclideanSpace.proj k).continuous.comp_continuousOn
      (continuous_eval.comp_continuousOn
        ((EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous).continuousOn.prodMk hγc))
  have hs : ContinuousOn (fun s => source sol₁ sol₀ k (s, γ s)) (Icc 0 T) :=
    (continuousOn_source sol₁ sol₀ hσ hdim k).comp (continuousOn_id.prodMk hγc)
      (fun s hs => ⟨hs, mem_univ _⟩)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun s => source sol₁ sol₀ k (s, γ s)) volume 0 t :=
    (hs.mono (by rw [uIcc_of_le ht.1]; exact hsub)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((hc sol₁).sub (hc sol₀)).mono hsub)
    (fun s hs => EAS.ClassicalVelocityDifference.along_characteristic sol₁ sol₀ hσ hdim k γ
      ⟨hs.1, hs.2.trans_le ht.2⟩ (hγd s ⟨hs.1, hs.2.trans_le ht.2⟩)) hi
  change (∫ s in (0 : ℝ)..t, source sol₁ sol₀ k (s, γ s)) =
    ((EAS.ClassicalDensityCharacteristics.velocity sol₁ t (γ t)) k -
      (EAS.ClassicalDensityCharacteristics.velocity sol₀ t (γ t)) k) -
    ((EAS.ClassicalDensityCharacteristics.velocity sol₁ 0 (γ 0)) k -
      (EAS.ClassicalDensityCharacteristics.velocity sol₀ 0 (γ 0)) k) at h
  linarith

end EAS.ClassicalVelocityDifferenceIntegral

#print axioms EAS.ClassicalVelocityDifferenceIntegral.integral_identity
