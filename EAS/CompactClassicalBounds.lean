import EAS.DensityMassContinuity
import EAS.ClassicalSpatialBounds

namespace EAS.CompactClassicalBounds

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The uniform norm bound is derived from compact-time continuity. -/
theorem exists_uniform_norm_bound {F : Type*} [NormedAddCommGroup F] {T : ℝ}
    (f : ℝ → F) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ C : ℝ≥0, ∀ s ∈ Icc 0 T, ‖f s‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨Real.toNNReal C, fun s hs => (hC s hs).trans (Real.le_coe_toNNReal C)⟩

/-- All numerical spatial and mass bounds used in the origin estimates
follow from the actual classical temporal topologies. Joint measurability
is stated separately so that the time families need only be regular on
this interval; the compact-time interface supplies it by extension. -/
theorem exists_uniformBounds {d : ℕ} {T : ℝ}
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2))
    (hρc : ContinuousOn ρ (Icc 0 T)) (huc : ContinuousOn u (Icc 0 T))
    (hDuc : ContinuousOn Du (Icc 0 T))
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hDu : ∀ s ∈ Icc 0 T, ∀ y, HasFDerivAt (u s) (Du s y) y)
    (hu0 : ∀ s ∈ Icc 0 T, u s 0 = 0) :
    Nonempty (EAS.OriginDensityEvolution.UniformBounds T (fun s => ρ s) (fun s => u s)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hρc
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  obtain ⟨K, hK⟩ := exists_uniform_norm_bound Du hDuc
  have hmass := EAS.DensityMassContinuity.continuousOn_mass (fun s => ρ s) hρ hL1
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hmass
  have hgrad (s : ℝ) (hs : s ∈ Icc 0 T) (y : OriginSpace d) : ‖Du s y‖ ≤ (K : ℝ) :=
    ((Du s).norm_coe_le_norm y).trans (hK s hs)
  refine ⟨{
    densityBound := M
    massBound := N
    velocityBound := U
    velocityLipschitz := K
    density_measurable := hρm
    velocity_measurable := hum
    density_integrable := hρ
    density_bounded := ?_
    mass_bounded := ?_
    velocity_lipschitz := ?_
    velocity_zero := hu0
    velocity_bounded := ?_
  }⟩
  · intro s hs y
    exact ((ρ s).norm_coe_le_norm y).trans (hM s hs)
  · intro s hs
    exact (le_abs_self _).trans (hN s hs)
  · intro s hs
    exact EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s) (hDu s hs) (hgrad s hs)
  · intro s hs y
    exact ((u s).norm_coe_le_norm y).trans (hU s hs)

end EAS.CompactClassicalBounds

#print axioms EAS.CompactClassicalBounds.exists_uniformBounds
