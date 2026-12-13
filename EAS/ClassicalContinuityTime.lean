import EAS.ClassicalContinuitySpatial
import EAS.OriginTimeBounds

namespace EAS.ClassicalContinuityTime

open MeasureTheory Set Metric
open scoped ContDiff

/-- A compact spatial test makes a jointly continuous classical source
integrable over a compact time interval, without a global spatial bound. -/
theorem test_spacetime_integrable {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (ψ : OriginSpace d → ℝ) (g : ℝ × OriginSpace d → ℝ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hm : Measurable g)
    (hg : ContinuousOn g ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d)))) :
    Integrable (fun p : ℝ × OriginSpace d => ψ p.2 * g p)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  let S := tsupport ψ
  have hS : MeasurableSet S := (isClosed_tsupport ψ).measurableSet
  have hcomp : IsCompact ((Icc (0 : ℝ) T) ×ˢ S) := isCompact_Icc.prod hc
  have hfcont : ContinuousOn (fun p : ℝ × OriginSpace d => ψ p.2 * g p)
      ((Icc 0 T) ×ˢ S) :=
    (hψ.comp continuous_snd).continuousOn.mul (hg.mono (prod_mono_right (subset_univ _)))
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn hfcont
  let C := max C₀ 0
  let major : OriginSpace d → ℝ := S.indicator (fun _ => C)
  have hCi : Integrable major :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hc.measure_lt_top.ne)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) (y : OriginSpace d) :
      |ψ y * g (s, y)| ≤ major y := by
    by_cases hy : y ∈ S
    · rw [show major y = C from indicator_of_mem hy _]
      exact (hC₀ (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
    · have hψ0 : ψ y = 0 := by
        by_contra hn
        exact hy (subset_closure hn)
      rw [hψ0, zero_mul, abs_zero]
      exact indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hfmeas : StronglyMeasurable (fun p : ℝ × OriginSpace d => ψ p.2 * g p) :=
    ((hψ.measurable.comp measurable_snd).mul hm).stronglyMeasurable
  have hslice (s : ℝ) : AEStronglyMeasurable (fun y => ψ y * g (s, y)) volume :=
    (hfmeas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun y => ψ y * g (s, y)) :=
    hCi.mono' (hslice s) (Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs] using hbound s hs y))
  apply EAS.OriginTimeBounds.spacetime_integrable (C := ∫ y, major y) hT hfmeas hi
  intro s hs
  exact integral_mono (hi s hs).abs hCi (hbound s hs)

end EAS.ClassicalContinuityTime

#print axioms EAS.ClassicalContinuityTime.test_spacetime_integrable
