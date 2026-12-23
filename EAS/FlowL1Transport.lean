import EAS.BiLipschitzIntegral
import Mathlib.MeasureTheory.Integral.Prod

namespace EAS.FlowL1Transport

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Uniform bi-Lipschitz distortion transfers space-time integrability
of a source to its pullback by a measurable family of homeomorphisms. -/
theorem integrable_pullback {d : ℕ} {t : ℝ} {K : ℝ≥0}
    (e : ℝ → (OriginSpace d ≃ₜ OriginSpace d)) (g : ℝ → OriginSpace d → ℝ)
    (he : ∀ s ∈ Ioc 0 t, LipschitzWith K (e s).symm)
    (hm : AEStronglyMeasurable (fun p : ℝ × OriginSpace d => g p.1 (e p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod volume))
    (hi : ∀ s ∈ Ioc 0 t, Integrable (g s))
    (htime : IntegrableOn (fun s => ∫ x, |g s x|) (Ioc 0 t)) :
    Integrable (fun p : ℝ × OriginSpace d => g p.1 (e p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact EAS.BiLipschitzIntegral.integrable_comp (e s) (he s hs) (hi s hs)
  · apply (htime.const_mul ((K : ℝ) ^ (d + 1))).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := EAS.BiLipschitzIntegral.integral_comp_le (e s) (he s hs) (hi s hs).norm
      (fun x => norm_nonneg (g s x))
    have hp : 0 ≤ (∫ x, |g s (e s x)|) := integral_nonneg (fun x => abs_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using h

set_option maxHeartbeats 800000 in
/-- The L1 estimate for an integrated transport equation with zero initial
data. It follows from Fubini and the actual volume bounds, without a
Jacobian or an assumed volume-preserving flow. -/
theorem norm_integral_le {d : ℕ} {t : ℝ} {K : ℝ≥0} (ht : 0 ≤ t)
    (e : ℝ → (OriginSpace d ≃ₜ OriginSpace d)) (f : OriginSpace d → ℝ)
    (g : ℝ → OriginSpace d → ℝ)
    (hforward : LipschitzWith K (e t))
    (hback : ∀ s ∈ Icc 0 t, LipschitzWith K (e s).symm)
    (hf : Integrable f)
    (hg : Integrable (fun p : ℝ × OriginSpace d => g p.1 (e p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod volume))
    (hi : ∀ s ∈ Ioc 0 t, Integrable (g s))
    (htime : IntegrableOn (fun s => ∫ x, |g s x|) (Ioc 0 t))
    (heq : ∀ a, f (e t a) = ∫ s in (0 : ℝ)..t, g s (e s a)) :
    (∫ x, |f x|) ≤ ((K : ℝ) ^ (d + 1)) ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, |g s x| := by
  let C : ℝ := (K : ℝ) ^ (d + 1)
  have hC : 0 ≤ C := by positivity
  have hfc := EAS.BiLipschitzIntegral.integrable_comp (e t) (hback t ⟨ht, le_rfl⟩) hf
  have hfirst : (∫ x, |f x|) ≤ C * ∫ a, |f (e t a)| := by
    have h := EAS.BiLipschitzIntegral.integral_comp_le (e t).symm hforward hfc.norm
      (fun a => norm_nonneg (f (e t a)))
    simpa only [Homeomorph.symm_symm, Homeomorph.apply_symm_apply, Real.norm_eq_abs] using h
  have hsecond : (∫ a, |f (e t a)|) ≤ ∫ s in (0 : ℝ)..t, ∫ a, |g s (e s a)| := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ ≤ ∫ a, ∫ s in Ioc 0 t, |g s (e s a)| := by
        apply integral_mono hfc.norm hg.norm.integral_prod_right
        intro a
        change |f (e t a)| ≤ ∫ s in Ioc 0 t, |g s (e s a)|
        rw [heq a, intervalIntegral.integral_of_le ht]
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun s : ℝ => g s (e s a))
            (μ := volume.restrict (Ioc 0 t)))
      _ = _ := (integral_integral_swap hg.norm).symm
  have hthird : (∫ s in (0 : ℝ)..t, ∫ a, |g s (e s a)|) ≤
      C * ∫ s in (0 : ℝ)..t, ∫ x, |g s x| := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht, ← integral_const_mul]
    apply integral_mono_ae hg.norm.integral_prod_left (htime.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (∫ a, |g s (e s a)|) ≤ C * ∫ x, |g s x|
    have hx := EAS.BiLipschitzIntegral.integral_comp_le (e s) (hback s ⟨hs.1.le, hs.2⟩)
      (hi s hs).norm (fun x => norm_nonneg (g s x))
    simpa only [Real.norm_eq_abs,C] using hx
  calc
    _ ≤ C * (C * ∫ s in (0 : ℝ)..t, ∫ x, |g s x|) :=
      hfirst.trans (mul_le_mul_of_nonneg_left (hsecond.trans hthird) hC)
    _ = _ := by dsimp only [C]; ring

end EAS.FlowL1Transport

#print axioms EAS.FlowL1Transport.norm_integral_le
