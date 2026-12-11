import EAS.OriginCutoffs

namespace EAS

open Filter
open scoped Topology

/-- At fixed time, remove the two cutoff errors from the integrated
continuity equation. The flux includes the sign and the factor σ.
The errors can depend simultaneously on both radii. -/
theorem origin_remove_cutoffs
    {n σ A B initial final flux : ℝ}
    {ε R startValue endValue main inner outer : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < n)
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hR : Tendsto R atTop atTop)
    (hstart : Tendsto startValue atTop (𝓝 initial))
    (hend : Tendsto endValue atTop (𝓝 final))
    (hmain : Tendsto main atTop (𝓝 flux))
    (hi : ∀ᶠ k in atTop, |inner k| ≤ A * (ε k) ^ (n - σ))
    (ho : ∀ᶠ k in atTop, |outer k| ≤ B * (R k) ^ (-(σ + 1)))
    (hid : ∀ᶠ k in atTop,
      endValue k - startValue k = main k + inner k + outer k) :
    final - initial = flux := by
  have hi0 : Tendsto inner atTop (𝓝 0) := by
    have hp : Continuous (fun r : ℝ => A * r ^ (n - σ)) :=
      continuous_const.mul (continuous_id.rpow_const
        (fun _ => Or.inr (sub_pos.mpr hdim).le))
    have ht : Tendsto (fun k => A * (ε k) ^ (n - σ)) atTop (𝓝 0) := by
      have hzero : Tendsto ε atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
      simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hdim).ne'] using
        (hp.continuousAt (x := 0)).tendsto.comp hzero
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hi) ht
  have ho0 : Tendsto outer atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < σ + 1 by linarith)).const_mul B
    have ht : Tendsto (fun k => B * (R k) ^ (-(σ + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using h.comp hR
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using ho) ht
  have hright : Tendsto (fun k => main k + inner k + outer k) atTop (𝓝 flux) := by
    simpa only [add_zero] using (hmain.add hi0).add ho0
  have heq : (fun k => endValue k - startValue k) =ᶠ[atTop]
      (fun k => main k + inner k + outer k) := hid
  exact tendsto_nhds_unique ((hend.sub hstart).congr' heq) hright

/-- Recover the time derivative once the integrated identity is known
on the existence interval, using a continuous extension of the flux. -/
theorem origin_deriv_of_integrated_flux {b flux : ℝ → ℝ}
    (hc : Continuous flux)
    {T : ℝ} (hid : ∀ x ∈ Set.Icc (0 : ℝ) T, b x - b 0 = ∫ s in (0 : ℝ)..x, flux s)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) : HasDerivAt b (flux t) t := by
  have hprimitive : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, flux s) (flux t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _)
      hc.continuousAt).hasDerivAt
  have heq : b =ᶠ[𝓝 t] (fun x => (∫ s in (0 : ℝ)..x, flux s) + b 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact sub_eq_iff_eq_add.mp (hid x ⟨hx.1.le, hx.2.le⟩)
  exact (hprimitive.add_const (b 0)).congr_of_eventuallyEq heq

end EAS
