import EAS.ClassicalTransportFlow

namespace EAS.FlowSupTransport

open MeasureTheory Set
open scoped NNReal

/-- A scalar integrated transport equation on an onto flow gives the
uniform bound, with all source estimates kept pointwise. -/
theorem pointwise {d : ℕ} {t C : ℝ} (ht : 0 ≤ t)
    (e : ℝ → (OriginSpace d ≃ₜ OriginSpace d)) (f : OriginSpace d → ℝ)
    (g : ℝ → OriginSpace d → ℝ) (E : ℝ → ℝ)
    (hE : IntervalIntegrable E volume 0 t)
    (hg : ∀ a, IntervalIntegrable (fun s => g s (e s a)) volume 0 t)
    (hb : ∀ s ∈ Icc 0 t, ∀ x, |g s x| ≤ C * E s)
    (heq : ∀ a, f (e t a) = ∫ s in (0 : ℝ)..t, g s (e s a)) :
    ∀ x, |f x| ≤ C * ∫ s in (0 : ℝ)..t, E s := by
  intro x
  obtain ⟨a, rfl⟩ := (e t).surjective x
  rw [heq a]
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, |g s (e s a)| := by
      simp only [intervalIntegral.integral_of_le ht]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun s : ℝ => g s (e s a))
          (μ := volume.restrict (Ioc 0 t)))
    _ ≤ ∫ s in (0 : ℝ)..t, C * E s := by
      apply intervalIntegral.integral_mono_on ht _ (hE.const_mul C) (fun s hs => hb s hs (e s a))
      simpa only [Real.norm_eq_abs] using (hg a).norm
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Comparing two characteristics controls the spatial Lipschitz norm
of a transported scalar without interchanging space and time derivatives. -/
theorem lipschitz {d : ℕ} {t C : ℝ} {L : ℝ≥0} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (e : ℝ → (OriginSpace d ≃ₜ OriginSpace d)) (f : OriginSpace d → ℝ)
    (g : ℝ → OriginSpace d → ℝ) (E : ℝ → ℝ)
    (hE : IntervalIntegrable E volume 0 t) (hEn : ∀ s ∈ Icc 0 t, 0 ≤ E s)
    (hg : ∀ a, IntervalIntegrable (fun s => g s (e s a)) volume 0 t)
    (hforward : ∀ s ∈ Icc 0 t, LipschitzWith L (e s))
    (hback : LipschitzWith L (e t).symm)
    (hb : ∀ s ∈ Icc 0 t, ∀ x y, dist (g s x) (g s y) ≤ C * E s * dist x y)
    (heq : ∀ a, f (e t a) = ∫ s in (0 : ℝ)..t, g s (e s a)) :
    LipschitzWith (Real.toNNReal (C * (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..t, E s)) f := by
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, E s := by
    rw [intervalIntegral.integral_of_le ht]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hEn s ⟨hs.1.le, hs.2⟩
  have hbound (a b : OriginSpace d) :
      |f (e t a) - f (e t b)| ≤ (C * (L : ℝ) * dist a b) * ∫ s in (0 : ℝ)..t, E s := by
    rw [heq a, heq b, ← intervalIntegral.integral_sub (hg a) (hg b)]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, |g s (e s a) - g s (e s b)| := by
        simp only [intervalIntegral.integral_of_le ht]
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun s : ℝ => g s (e s a) - g s (e s b))
            (μ := volume.restrict (Ioc 0 t)))
      _ ≤ ∫ s in (0 : ℝ)..t, (C * (L : ℝ) * dist a b) * E s := by
        apply intervalIntegral.integral_mono_on ht _ (hE.const_mul _) _
        · simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hg a).sub (hg b)).norm
        · intro s hs
          calc
            _ ≤ C * E s * dist (e s a) (e s b) := by simpa only [Real.dist_eq] using hb s hs (e s a) (e s b)
            _ ≤ C * E s * ((L : ℝ) * dist a b) :=
              mul_le_mul_of_nonneg_left ((hforward s hs).dist_le_mul a b) (mul_nonneg hC (hEn s hs))
            _ = _ := by ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by positivity)]
  obtain ⟨a, rfl⟩ := (e t).surjective x
  obtain ⟨b, rfl⟩ := (e t).surjective y
  have hdist : dist a b ≤ (L : ℝ) * dist (e t a) (e t b) := by
    simpa only [Homeomorph.symm_apply_apply] using hback.dist_le_mul (e t a) (e t b)
  calc
    _ = |f (e t a) - f (e t b)| := Real.dist_eq _ _
    _ ≤ (C * (L : ℝ) * dist a b) * ∫ s in (0 : ℝ)..t, E s := hbound a b
    _ ≤ (C * (L : ℝ) * ((L : ℝ) * dist (e t a) (e t b))) * ∫ s in (0 : ℝ)..t, E s := by
      gcongr
    _ = _ := by ring

end EAS.FlowSupTransport

#print axioms EAS.FlowSupTransport.lipschitz
