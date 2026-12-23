import EAS.OriginDensityEvolution
import EAS.OriginCutoffLimit

namespace EAS

open Set

/-- A closed-interval strengthening of `continuation_primitive`, obtained from
its same clamped-integral construction. -/
theorem review_continuation_primitive_closed {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ t ∈ Icc 0 T, F t = ∫ s in (0 : ℝ)..t, f s) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt F (f t) (Icc 0 T) t) := by
  let p : ℝ → ℝ := fun x => max 0 (min x T)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have hmem (x : ℝ) : p x ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc 0 T) : p x = x := by
    simp only [p, min_eq_left hx.2, max_eq_right hx.1]
  have hc : Continuous (fun x => f (p x)) :=
    hf.comp_continuous hp hmem
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, f (p s)
  have hd (t : ℝ) : HasDerivAt F (f (p t)) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).hasDerivAt
  refine ⟨F, continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt), ?_, ?_⟩
  · intro t ht
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    exact congrArg f (hfix x ⟨hx.1, hx.2.trans ht.2⟩)
  · intro t ht
    simpa only [hfix t ht] using (hd t).hasDerivWithinAt

/-- The integrated flux identity gives continuity and derivative-within on the
whole compact interval, including one-sided endpoint derivatives. -/
theorem review_origin_closed_regular_of_integrated_flux {b flux : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn flux (Icc 0 T))
    (hid : ∀ t ∈ Icc (0 : ℝ) T,
      b t - b 0 = ∫ s in (0 : ℝ)..t, flux s) :
    ContinuousOn b (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt b (flux t) (Icc 0 T) t := by
  obtain ⟨F, hFc, hFeq, hFd⟩ := review_continuation_primitive_closed hT hc
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) : b t = F t + b 0 := by
    rw [hFeq t ht]
    exact sub_eq_iff_eq_add.mp (hid t ht)
  refine ⟨(hFc.add continuous_const).continuousOn.congr heq, ?_⟩
  intro t ht
  apply ((hFd t ht).add_const (b 0)).congr_of_eventuallyEq
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact heq s hs
  exact heq t ht

end EAS

#print axioms EAS.review_continuation_primitive_closed
#print axioms EAS.review_origin_closed_regular_of_integrated_flux

namespace EAS.OriginDensityEvolution
open MeasureTheory Set

theorem regular_closed {d : ℕ} {σ T : ℝ}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (hT : 0 ≤ T) (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (bounds : UniformBounds T ρ u)
    (hweak : ∀ r ∈ Icc 0 T, EAS.OriginWeakDensity.TestedContinuity r ρ u)
    (hflux : ContinuousOn (fun s => -σ * ∑ j : Fin (d + 1),
      EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T)) :
    ContinuousOn (fun s => EAS.originConvolution σ (ρ s)) (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => EAS.originConvolution σ (ρ s))
        (-σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j) (Icc 0 T) s :=
  EAS.review_origin_closed_regular_of_integrated_flux hT hflux (integrated_on hσ hdim bounds hweak)

end EAS.OriginDensityEvolution
