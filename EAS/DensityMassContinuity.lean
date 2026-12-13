import EAS.OriginDensityEvolution

namespace EAS.DensityMassContinuity

open MeasureTheory Set Filter
open scoped Topology

/-- Continuity of the actual L1 mass, without identifying representatives
in a quotient space: the norm difference is bounded by the L1 increment. -/
theorem mass_sub_bound {d : ℕ} {ρ ν : OriginSpace d → ℝ}
    (hρ : Integrable ρ) (hν : Integrable ν) :
    |(∫ y, |ρ y|) - (∫ y, |ν y|)| ≤ ∫ y, |ρ y - ν y| := by
  rw [← integral_sub hρ.abs hν.abs]
  calc
    _ ≤ ∫ y, ‖|ρ y| - |ν y|‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono (hρ.abs.sub hν.abs).norm (hρ.sub hν).abs
      intro y
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using abs_abs_sub_abs_le_abs_sub (ρ y) (ν y)

theorem continuousOn_mass {d : ℕ} {T : ℝ} (ρ : ℝ → OriginSpace d → ℝ)
    (hi : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|)
      (𝓝[Icc 0 T] s) (𝓝 0)) :
    ContinuousOn (fun s => ∫ y, |ρ s y|) (Icc 0 T) := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ (hL1 s hs)
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [Real.norm_eq_abs] using mass_sub_bound (hi r hr) (hi s hs)

end EAS.DensityMassContinuity

#print axioms EAS.DensityMassContinuity.continuousOn_mass
