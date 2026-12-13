import EAS.OriginDensityTest
import EAS.OriginTimeBounds

namespace EAS.OriginDensityMeasurable

open MeasureTheory

private theorem derivative_measurable {d : ℕ} (r : ℝ)
    {u : ℝ → OriginSpace d → OriginSpace d}
    (hu : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2)) :
    Measurable (fun p : ℝ × OriginSpace d =>
      EAS.AlignmentCutoffs.cutoffDeriv r p.2 (u p.1 p.2)) := by
  have happ : Continuous (fun q : (OriginSpace d →L[ℝ] ℝ) × OriginSpace d => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact happ.measurable.comp
    (((EAS.AlignmentCutoffs.cutoffDeriv_continuous r).measurable.comp measurable_snd).prodMk hu)

theorem inner_measurable {d : ℕ} (ε R σ : ℝ)
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hρ : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hu : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2)) :
    Measurable (fun p : ℝ × OriginSpace d =>
      EAS.OriginDensityCutoffs.innerError ε R σ (ρ p.1) (u p.1) p.2) := by
  have hk : Measurable (fun p : ℝ × OriginSpace d => ‖p.2‖ ^ (-σ)) := by fun_prop
  exact (((derivative_measurable ε hu).mul
    (measurable_const.sub ((EAS.AlignmentCutoffs.cutoff_smooth R).continuous.measurable.comp
      measurable_snd))).mul hk).mul hρ

theorem outer_measurable {d : ℕ} (ε R σ : ℝ)
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hρ : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hu : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2)) :
    Measurable (fun p : ℝ × OriginSpace d =>
      EAS.OriginDensityCutoffs.outerError ε R σ (ρ p.1) (u p.1) p.2) := by
  have hk : Measurable (fun p : ℝ × OriginSpace d => ‖p.2‖ ^ (-σ)) := by fun_prop
  exact (((((EAS.AlignmentCutoffs.cutoff_smooth ε).continuous.measurable.comp measurable_snd).mul
    (derivative_measurable R hu)).neg).mul hk).mul hρ

end EAS.OriginDensityMeasurable

#print axioms EAS.OriginDensityMeasurable.inner_measurable
#print axioms EAS.OriginDensityMeasurable.outer_measurable
