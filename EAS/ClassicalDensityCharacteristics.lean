import EAS.ClassicalTrajectoryChain
import EAS.DensityFlow

namespace EAS.ClassicalDensityCharacteristics

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def density {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) : ℝ → (OriginSpace d →ᵇ ℝ) :=
  EAS.ClassicalInterval.extend hT sol.fields.density

noncomputable def velocity {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) : ℝ → (OriginSpace d →ᵇ OriginSpace d) :=
  EAS.ClassicalInterval.extend hT sol.fields.velocity

noncomputable def divergence {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (s : ℝ) (x : OriginSpace d) : ℝ :=
  ∑ j : Fin (d + 1), ((EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv s x)
    (EuclideanSpace.single j 1)) j

/-- The density formula along a genuine classical characteristic,
including the endpoints of the compact time interval. The scalar
transport ODE is derived from the PDE by the space-time chain rule. -/
theorem density_along_characteristic {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (γ : ℝ → OriginSpace d)
    (hγc : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ s ∈ Ioo 0 T, HasDerivAt γ (velocity sol s (γ s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    density sol t (γ t) = density sol 0 (γ 0) *
      Real.exp (-(∫ s in (0 : ℝ)..t, divergence sol s (γ s))) := by
  let ρ := density sol
  let Dρ := EAS.ClassicalInterval.extend hT sol.fields.densityDeriv
  let u := velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  let q := EAS.ClassicalDensitySource.source ρ Dρ u Du
  let D : ℝ × OriginSpace d → (OriginSpace d →L[ℝ] ℝ) := fun p => Dρ p.1 p.2
  have hρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have hDρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.densityDeriv_continuous
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have hsub : ((Ioo (0 : ℝ) T) ×ˢ (univ : Set (OriginSpace d))) ⊆
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  have hqc := (EAS.ClassicalDensitySource.continuousOn_source ρ Dρ u Du
    hρc.continuousOn hDρc.continuousOn huc.continuousOn hDuc.continuousOn).mono hsub
  have hDc := (EAS.ClassicalDensitySource.eval_continuousOn Dρ hDρc.continuousOn).mono hsub
  have hρcurve : ContinuousOn (fun s => ρ s (γ s)) (Icc 0 T) := by
    have he : Continuous (fun p : (OriginSpace d →ᵇ ℝ) × OriginSpace d => p.1 p.2) := continuous_eval
    exact he.comp_continuousOn (hρc.continuousOn.prodMk hγc)
  have hDuCurve : ContinuousOn (fun s => Du s (γ s)) (Icc 0 T) := by
    have he : Continuous (fun p : (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) × OriginSpace d =>
      p.1 p.2) := continuous_eval
    exact he.comp_continuousOn (hDuc.continuousOn.prodMk hγc)
  have hdiv : ContinuousOn (fun s => divergence sol s (γ s)) (Icc 0 T) := by
    apply continuousOn_finsetSum
    intro j _
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      (hDuCurve.clm_apply continuousOn_const)
  have hODE (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => ρ r (γ r)) (-(divergence sol s (γ s)) * ρ s (γ s)) s := by
    have h := EAS.ClassicalTrajectoryChain.derivative_on_curve
      (fun r => ρ r) q D sol.density_equation
      (fun r _ => sol.fields.density_hasFDerivAt (projIcc 0 T hT r))
      hqc hDc γ (u s (γ s)) hs (hγd s hs)
    have heq : q (s, γ s) + D (s, γ s) (u s (γ s)) =
        -(divergence sol s (γ s)) * ρ s (γ s) := by
      dsimp only [q, D, EAS.ClassicalDensitySource.source, divergence, ρ, u, density, velocity, Du, Dρ]
      ring
    rw [heq] at h
    exact h
  exact EAS.density_along_flow hρcurve hdiv hODE ht

/-- Initial nonnegative density remains nonnegative when a classical
characteristic family covers space at each time. Flow existence and
surjectivity remain explicit; the transport equation is derived. -/
theorem nonneg_of_onto_characteristics {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (X : ℝ → OriginSpace d → OriginSpace d)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (hXd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => X r a) (velocity sol s (X s a)) s)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hinit : ∀ x, 0 ≤ density sol 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ density sol t x := by
  intro t ht x
  obtain ⟨a, ha⟩ := honto t ht x
  rw [← ha, density_along_characteristic sol (fun s => X s a) (hXc a) (hXd a) ht]
  exact mul_nonneg (hinit _) (Real.exp_pos _).le

end EAS.ClassicalDensityCharacteristics

#print axioms EAS.ClassicalDensityCharacteristics.density_along_characteristic
#print axioms EAS.ClassicalDensityCharacteristics.nonneg_of_onto_characteristics
