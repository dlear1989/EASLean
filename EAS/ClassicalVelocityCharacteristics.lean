import EAS.ClassicalDensityCharacteristics
import EAS.AlignmentMoving

namespace EAS.ClassicalVelocityCharacteristics

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual Euler–alignment velocity PDE reduces to pure alignment
on a genuine characteristic. Joint source continuity and the chain rule
are derived from the classical solution, not supplied as trajectory ODEs. -/
theorem velocity_along_characteristic {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (j : Fin (d + 1)) (γ : ℝ → OriginSpace d) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (hγ : HasDerivAt γ (EAS.ClassicalDensityCharacteristics.velocity sol s (γ s)) s) :
    HasDerivAt (fun t => (EAS.ClassicalDensityCharacteristics.velocity sol t (γ t)) j)
      (EAS.AlignmentIntegrability.alignment σ (EAS.ClassicalDensityCharacteristics.density sol s)
        (EAS.AlignmentTime.component j (EAS.ClassicalDensityCharacteristics.velocity sol s)) (γ s)) s := by
  let ρ := EAS.ClassicalDensityCharacteristics.density sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  let v : ℝ → (OriginSpace d →ᵇ ℝ) := fun t => EAS.AlignmentTime.component j (u t)
  let f : ℝ → OriginSpace d → ℝ := fun t x => (u t x) j
  let q : ℝ × OriginSpace d → ℝ := fun p =>
    EAS.AlignmentIntegrability.alignment σ (ρ p.1) (v p.1) p.2 - (Du p.1 p.2 (u p.1 p.2)) j
  let D : ℝ × OriginSpace d → (OriginSpace d →L[ℝ] ℝ) := fun p =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp (Du p.1 p.2)
  have hρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hvc : Continuous v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).compLeftContinuousBounded (OriginSpace d)).continuous.comp huc
  have hρi (t : ℝ) (_ : t ∈ Icc 0 T) : Integrable (ρ t) :=
    sol.fields.density_integrable (projIcc 0 T hT t)
  have hL1 (t : ℝ) (_ : t ∈ Icc 0 T) : Tendsto (fun r => ∫ y, |ρ r y - ρ t y|)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hp : Tendsto (projIcc 0 T hT) (𝓝[Icc 0 T] t) (𝓝 (projIcc 0 T hT t)) :=
      continuous_projIcc.continuousWithinAt.tendsto
    exact (sol.fields.density_L1_continuous (projIcc 0 T hT t)).comp hp
  have hA := EAS.AlignmentMoving.continuousOn_joint hσ hdim ρ v hρi hρc.continuousOn hvc.continuousOn hL1
  have hU := EAS.ClassicalDensitySource.eval_continuousOn (T := T) u huc.continuousOn
  have hDU := EAS.ClassicalDensitySource.eval_continuousOn (T := T) Du hDuc.continuousOn
  have hsub : ((Ioo (0 : ℝ) T) ×ˢ (univ : Set (OriginSpace d))) ⊆
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hqc : ContinuousOn q ((Ioo 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    (hA.sub ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (hDU.clm_apply hU))).mono hsub
  have hDc : ContinuousOn D ((Ioo 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    (continuousOn_const.clm_comp hDU).mono hsub
  have h := EAS.ClassicalTrajectoryChain.derivative_on_curve f q D
    (fun t ht x => sol.velocity_equation t ht x j)
    (fun t _ x => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT t) x))
    hqc hDc γ (u s (γ s)) hs hγ
  have heq : q (s, γ s) + D (s, γ s) (u s (γ s)) =
      EAS.AlignmentIntegrability.alignment σ (ρ s) (v s) (γ s) := by
    dsimp only [q, D, ContinuousLinearMap.comp_apply]
    change EAS.AlignmentIntegrability.alignment σ (ρ s) (v s) (γ s) -
      (Du s (γ s) (u s (γ s))) j + (Du s (γ s) (u s (γ s))) j = _
    ring
  rw [heq] at h
  exact h

end EAS.ClassicalVelocityCharacteristics

#print axioms EAS.ClassicalVelocityCharacteristics.velocity_along_characteristic
