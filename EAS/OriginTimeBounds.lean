import EAS.OriginSpacetime

namespace EAS.OriginTimeBounds

open MeasureTheory Set

/-- A measurable uniformly bounded scalar function is integrable on a
compact time interval; the bound is only needed on that interval. -/
theorem interval_integrable {t C : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hm : StronglyMeasurable f) (hb : ∀ s ∈ Icc 0 t, |f s| ≤ C) :
    IntervalIntegrable f volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc 0 t) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  exact hc.mono' hm.aestronglyMeasurable.restrict (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs] using hb s ⟨hs.1.le, hs.2⟩)

/-- Uniform absolute slice bounds provide the product integrability
required to remove the spatial cutoffs in the continuity equation. -/
theorem spacetime_integrable {d : ℕ} {t C : ℝ}
    {F : ℝ × OriginSpace d → ℝ} (ht : 0 ≤ t) (hm : StronglyMeasurable F)
    (hi : ∀ s ∈ Icc 0 t, Integrable (fun y => F (s, y)))
    (hb : ∀ s ∈ Icc 0 t, (∫ y, |F (s, y)|) ≤ C) :
    Integrable F ((volume.restrict (Ioc 0 t)).prod volume) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hi s ⟨hs.1.le, hs.2⟩
  · have hm' : StronglyMeasurable (fun s => ∫ y, |F (s, y)|) :=
      hm.norm.integral_prod_right'
    have hbound : ∀ s ∈ Icc 0 t, |(∫ y, |F (s, y)|)| ≤ C := by
      intro s hs
      rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
      exact hb s hs
    have hh := interval_integrable ht hm' hbound
    convert (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hh using 1;
      simp only [IntegrableOn, Real.norm_eq_abs]

/-- Time integration preserves the quantitative cutoff estimates. -/
theorem time_integral_bound {t C : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, |f s| ≤ C) :
    |∫ s in (0 : ℝ)..t, f s| ≤ C * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := f) (C := C) (fun s hs => by
      rw [uIoc_of_le ht] at hs
      simpa only [Real.norm_eq_abs] using hb s ⟨hs.1.le, hs.2⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using h

end EAS.OriginTimeBounds

#print axioms EAS.OriginTimeBounds.spacetime_integrable
#print axioms EAS.OriginTimeBounds.time_integral_bound
