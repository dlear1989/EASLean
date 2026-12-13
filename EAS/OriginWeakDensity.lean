import EAS.OriginDensityMeasurable
import EAS.OriginPhysicalFlux
import EAS.OriginIntegratedIdentity

namespace EAS.OriginWeakDensity

open MeasureTheory Set Filter Metric
open scoped NNReal Topology ContDiff

/-- The continuity equation tested against arbitrary smooth compactly
supported spatial functions, integrated over this time interval.
This is a PDE hypothesis, not an origin convolution identity. -/
def TestedContinuity {d : ℕ} (t : ℝ)
    (ρ : ℝ → OriginSpace d → ℝ) (u : ℝ → OriginSpace d → OriginSpace d) : Prop :=
  ∀ ψ : OriginSpace d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ y, ψ y * ρ t y) - (∫ y, ψ y * ρ 0 y) =
      ∫ s in (0 : ℝ)..t, ∫ y, fderiv ℝ ψ y (u s y) * ρ s y

/-- Derive the integrated density convolution identity from the tested
continuity equation. All three cutoff limits, their quantitative error
bounds and absolute space-time integrability are proved from the
uniform spatial bounds below. -/
theorem integrated_identity {d : ℕ} {σ t M N U : ℝ} {K : ℝ≥0}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    {e r : ℕ → ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)
    (hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2))
    (hρ : ∀ s ∈ Icc 0 t, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 t, ∀ y, |ρ s y| ≤ M)
    (hN : ∀ s ∈ Icc 0 t, (∫ y, |ρ s y|) ≤ N)
    (hu : ∀ s ∈ Icc 0 t, LipschitzWith K (u s))
    (hu0 : ∀ s ∈ Icc 0 t, u s 0 = 0)
    (hU : ∀ s ∈ Icc 0 t, ∀ y, ‖u s y‖ ≤ U)
    (hweak : TestedContinuity t ρ u) :
    EAS.originConvolution σ (ρ t) - EAS.originConvolution σ (ρ 0) =
      ∫ s in (0 : ℝ)..t, ∫ y, EAS.OriginPhysicalFlux.flux σ ρ u (s, y) := by
  obtain ⟨C, hCpos, hC⟩ := EAS.AlignmentCutoffs.profile_derivative_bound d
  let A : ℝ := 2 * (C * (K : ℝ) * M) * (∫ _y in ball (0 : OriginSpace d) 2, (1 : ℝ))
  let B : ℝ := C * U * N
  let F := EAS.OriginPhysicalFlux.flux σ ρ u
  let I : ℕ → ℝ → ℝ := fun k s => ∫ y, EAS.OriginDensityCutoffs.innerError (e k) (r k) σ (ρ s) (u s) y
  let O : ℕ → ℝ → ℝ := fun k s => ∫ y, EAS.OriginDensityCutoffs.outerError (e k) (r k) σ (ρ s) (u s) y
  have hU0 : 0 ≤ U := (norm_nonneg (u 0 0)).trans (hU 0 ⟨le_rfl, ht⟩ 0)
  have hF : Integrable F ((volume.restrict (Ioc 0 t)).prod volume) :=
    EAS.OriginPhysicalFlux.integrable ht hσ.le hdim hρm hum hρ hM hN hu hu0
  have hFs (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (fun y => F (s, y)) := by
    exact (integrable_finsetSum _ (fun j _ => (EAS.OriginFluxBound.integral_abs_bound j
      hσ.le hdim (hρ s hs) (hM s hs) (hu s hs) (hu0 s hs)).1)).const_mul (-σ)
  have hIb (k : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |I k s| ≤ A * (e k) ^ (((d + 1 : ℕ) : ℝ) - σ) :=
    (EAS.OriginDensityCutoffs.inner_bound (R := r k) (ep k) hσ.le hCpos.le hC
      (hρ s hs) (hM s hs) (hu s hs) (hu0 s hs)).2
  have hOb (k : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t) :
      |O k s| ≤ B * (r k) ^ (-(σ + 1)) := by
    exact (EAS.OriginDensityCutoffs.outer_bound (ε := e k) (rp k) hσ.le hCpos.le hC
      (hρ s hs) (hu s hs).continuous (hU s hs)).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hN s hs) (mul_nonneg hCpos.le hU0))
        (Real.rpow_nonneg (rp k).le _))
  have hIi (k : ℕ) : IntervalIntegrable (I k) volume 0 t :=
    EAS.OriginTimeBounds.interval_integrable ht
      (EAS.OriginDensityMeasurable.inner_measurable (e k) (r k) σ hρm hum).stronglyMeasurable.integral_prod_right'
      (hIb k)
  have hOi (k : ℕ) : IntervalIntegrable (O k) volume 0 t :=
    EAS.OriginTimeBounds.interval_integrable ht
      (EAS.OriginDensityMeasurable.outer_measurable (e k) (r k) σ hρm hum).stronglyMeasurable.integral_prod_right'
      (hOb k)
  apply EAS.origin_integrated_identity_of_truncated_continuity
    (e := e) (r := r) (inner := fun k => ∫ s in (0 : ℝ)..t, I k s)
    (outer := fun k => ∫ s in (0 : ℝ)..t, O k s)
    (A := A * t) (B := B * t) ht (ρ 0) (ρ t) F ep rp ez ri hσ hdim
    (hρ 0 ⟨le_rfl, ht⟩) (hρ t ⟨ht, le_rfl⟩)
    (hM 0 ⟨le_rfl, ht⟩) (hM t ⟨ht, le_rfl⟩) hF
  · intro s
    simp only [F, EAS.OriginPhysicalFlux.flux, EAS.OriginFluxBound.term,
      PiLp.zero_apply, zero_mul, zero_div, Finset.sum_const_zero, mul_zero]
  · apply Filter.Eventually.of_forall
    intro k
    convert EAS.OriginTimeBounds.time_integral_bound ht (hIb k) using 1 <;>
      simp only [Nat.cast_add, Nat.cast_one] <;> ring
  · apply Filter.Eventually.of_forall
    intro k
    convert EAS.OriginTimeBounds.time_integral_bound ht (hOb k) using 1 <;> ring
  · apply Filter.Eventually.of_forall
    intro k
    have hmain (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable
        (fun y => EAS.cutoffPair (ep k) (rp k) y * F (s, y)) :=
      (hFs s hs).bdd_mul (EAS.cutoffPair_smooth (ep k) (rp k)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => by
          have hb := EAS.cutoffPair_bounds (ep k) (rp k) y
          simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2))
    have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
        (∫ y, fderiv ℝ (EAS.OriginDensityTest.test (ep k) (rp k) σ) y (u s y) * ρ s y) =
        (∫ y, EAS.cutoffPair (ep k) (rp k) y * F (s, y)) + I k s + O k s := by
      have hi := (EAS.OriginDensityCutoffs.inner_bound (R := r k) (ep k) hσ.le hCpos.le hC
        (hρ s hs) (hM s hs) (hu s hs) (hu0 s hs)).1
      have ho := (EAS.OriginDensityCutoffs.outer_bound (ε := e k) (rp k) hσ.le hCpos.le hC
        (hρ s hs) (hu s hs).continuous (hU s hs)).1
      have heq : (fun y => fderiv ℝ (EAS.OriginDensityTest.test (ep k) (rp k) σ) y (u s y) * ρ s y) =
          fun y => EAS.cutoffPair (ep k) (rp k) y * F (s, y) +
            EAS.OriginDensityCutoffs.innerError (e k) (r k) σ (ρ s) (u s) y +
            EAS.OriginDensityCutoffs.outerError (e k) (r k) σ (ρ s) (u s) y := by
        funext y
        rw [EAS.OriginDensityTest.flux_decomposition]
        dsimp only [F]
        rw [EAS.OriginPhysicalFlux.flux_eq]
      have hadd1 := integral_add ((hmain s hs).add hi) ho
      have hadd2 := integral_add (hmain s hs) hi
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [heq, hadd1, hadd2]
    have hweight : Integrable (fun p : ℝ × OriginSpace d =>
        EAS.cutoffPair (ep k) (rp k) p.2 * F p) ((volume.restrict (Ioc 0 t)).prod volume) :=
      hF.bdd_mul (((EAS.cutoffPair_smooth (ep k) (rp k)).continuous.measurable.comp
        measurable_snd).aestronglyMeasurable) (Filter.Eventually.of_forall (fun p => by
          have hb := EAS.cutoffPair_bounds (ep k) (rp k) p.2
          simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2))
    have hmi : IntervalIntegrable
        (fun s => ∫ y, EAS.cutoffPair (ep k) (rp k) y * F (s, y)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hweight.integral_prod_left
    have hw := hweak (EAS.OriginDensityTest.test (ep k) (rp k) σ)
      (EAS.OriginDensityTest.test_smooth (ep k) (rp k) σ)
      (EAS.OriginDensityTest.test_compact (ep k) (rp k) σ)
    simp only [EAS.OriginDensityTest.test, mul_assoc] at hw
    calc
      _ = ∫ s in (0 : ℝ)..t, ∫ y,
          fderiv ℝ (EAS.OriginDensityTest.test (ep k) (rp k) σ) y (u s y) * ρ s y := hw
      _ = ∫ s in (0 : ℝ)..t,
          ((∫ y, EAS.cutoffPair (ep k) (rp k) y * F (s, y)) + I k s + O k s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact hpoint s hs
      _ = _ := by
        rw [intervalIntegral.integral_add (hmi.add (hIi k)) (hOi k),
          intervalIntegral.integral_add hmi (hIi k)]

end EAS.OriginWeakDensity

#print axioms EAS.OriginWeakDensity.integrated_identity
