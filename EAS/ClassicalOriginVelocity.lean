import EAS.OriginSourceUniformLip
import EAS.OriginDensityClassical

namespace EAS.ClassicalOriginVelocity

open MeasureTheory Set Metric Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def coefficient {d : ℕ}
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))) (s : ℝ) : ℝ :=
  (Du s 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0

/-- The longitudinal temporal identity from the actual classical
velocity PDE. Source continuity, its spatial derivative and its uniform
local Lipschitz bound are all derived from the genuine fields.
The density convolution continuity is supplied by the density identity. -/
theorem regular {d : ℕ} {σ T : ℝ} {J : ℝ≥0}
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (DDu : ℝ → OriginSpace d → (OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d)))
    (bounds : EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) (fun s => u s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (huc : ContinuousOn u (Icc 0 T))
    (hDuc : ContinuousOn Du (Icc 0 T))
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hDDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (Du s) (DDu s y) y)
    (hJ : ∀ s ∈ Icc 0 T, ∀ y, ‖DDu s y‖ ≤ (J : ℝ))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun z => ∫ y, |ρ z y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hb : ContinuousOn (fun s => EAS.originConvolution σ (ρ s)) (Icc 0 T))
    (heven : ∀ t ∈ Icc 0 T, ∀ j : Fin d, ∀ s,
      (u t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
        (u t (EAS.OriginLongitudinalFields.axis s)) j.succ)
    (hPDE : ∀ s ∈ Ioo 0 T, ∀ x : OriginSpace d,
      HasDerivAt (fun z => (u z x) 0) (EAS.AlignmentTime.source σ ρ u Du x s) s) :
    ContinuousOn (coefficient Du) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (coefficient Du)
        (-(coefficient Du s)^2 - EAS.originConvolution σ (ρ s) * coefficient Du s +
          σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) s := by
  let a := coefficient Du
  let F : ℝ → ℝ → ℝ := fun x s => EAS.AlignmentTime.source σ ρ u Du
    (EAS.OriginLongitudinalFields.axis x) s
  let K := bounds.velocityLipschitz
  let U := Real.toNNReal bounds.velocityBound
  let C : ℝ≥0 := Real.toNNReal ((σ + 1) * (K : ℝ) *
      (bounds.densityBound * EAS.SingularConvolution.unitKernelMass d σ + bounds.massBound)) +
        ∑ _k : Fin (d + 1), (U * J + K * K)
  have hU0 : 0 ≤ bounds.velocityBound :=
    (norm_nonneg (u 0 0)).trans (bounds.velocity_bounded 0 ⟨le_rfl, hT⟩ 0)
  have hU (s : ℝ) (hs : s ∈ Icc 0 T) (y : OriginSpace d) : ‖u s y‖ ≤ (U : ℝ) := by
    simpa only [U, Real.coe_toNNReal _ hU0] using bounds.velocity_bounded s hs y
  have hK (s : ℝ) (hs : s ∈ Icc 0 T) (y : OriginSpace d) : ‖Du s y‖ ≤ (K : ℝ) :=
    (hDu s hs y).le_of_lipschitz (bounds.velocity_lipschitz s hs)
  have ha : ContinuousOn a (Icc 0 T) := EAS.OriginLongitudinalFields.coefficient_continuousOn Du hDuc
  have hI0 := EAS.OriginDensityClassical.coordinate_continuousOn ρ (fun s => u s) Du bounds
    hσ hdim hDu hρc hDuc hL1 (0 : Fin (d + 1))
  have hsource : ContinuousOn (fun s => -(a s)^2 - EAS.originConvolution σ (ρ s) * a s +
      σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) (Icc 0 T) :=
    ((ha.pow 2).neg.sub (hb.mul ha)).add (continuousOn_const.mul hI0)
  have hF (x : ℝ) : ContinuousOn (F x) (Icc 0 T) :=
    EAS.AlignmentTime.continuousOn_source hσ hdim ρ u Du bounds.density_integrable hρc huc hDuc hL1 _
  have hD (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (fun x => F x s)
      (-(a s)^2 - EAS.originConvolution σ (ρ s) * a s +
        σ * EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) 0) 0 :=
    EAS.OriginClassicalSource.derivative_at_origin (ρ s) (u s) (Du s) (DDu s) hσ hdim
      (bounds.density_integrable s hs) (bounds.density_bounded s hs)
      (bounds.velocity_lipschitz s hs) (bounds.velocity_zero s hs) (bounds.velocity_bounded s hs)
      (hDu s hs) (hDDu s hs) (heven s hs)
  have hLip (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith C (fun x => F x s) :=
    EAS.OriginSourceUniformLip.source_lipschitz (ρ s) (u s) (Du s) (DDu s) hσ hdim
      (bounds.density_integrable s hs) (bounds.density_bounded s hs) (bounds.mass_bounded s hs)
      (hDu s hs) (hDDu s hs) (hU s hs) (hK s hs) (hJ s hs)
  have hV (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (EAS.OriginAssembly.axisVelocity (fun z => u z) s) (a s) 0 := by
    convert EAS.OriginLongitudinalFields.axis_component_derivative (u s) (Du s) (hDu s hs) 0 0 using 1
    · ext x
      rfl
    · simp [a, coefficient, EAS.OriginLongitudinalFields.axis]
  have hVel (s : ℝ) (hs : s ∈ Icc 0 T) : ∀ᶠ x in 𝓝 (0 : ℝ),
      EAS.OriginAssembly.axisVelocity (fun z => u z) s x -
        EAS.OriginAssembly.axisVelocity (fun z => u z) 0 x = ∫ z in (0 : ℝ)..s, F x z := by
    apply Filter.Eventually.of_forall
    intro x
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := fun _ hz => ⟨hz.1, hz.2.trans hs.2⟩
    have hcont : ContinuousOn (fun z => (u z (EAS.OriginLongitudinalFields.axis x)) 0) (Icc 0 s) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).continuous.comp_continuousOn
        (((BoundedContinuousFunction.evalCLM ℝ _).continuous.comp_continuousOn huc).mono hsub)
    have hFI : IntervalIntegrable (F x) volume 0 s :=
      ((hF x).mono (by rw [uIcc_of_le hs.1]; exact hsub)).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont
      (fun z hz => hPDE z ⟨hz.1, hz.2.trans_le hs.2⟩ _) hFI).symm
  apply EAS.OriginVelocity.derivative_from_integrated_velocity (L := (C : ℝ)) hT zero_lt_one
    (EAS.OriginAssembly.axisVelocity (fun z => u z)) a _ F hV hsource
    (fun x _ => hF x) _ hD hVel
  intro s hs
  have hCeq : Real.nnabs (C : ℝ) = C := by
    ext
    exact abs_of_nonneg C.coe_nonneg
  rw [hCeq]
  exact (hLip s hs).lipschitzOnWith

end EAS.ClassicalOriginVelocity

#print axioms EAS.ClassicalOriginVelocity.regular
