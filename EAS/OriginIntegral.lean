import Mathlib
import EAS.OriginIntegrability

namespace EAS

open MeasureTheory Set Metric
open scoped NNReal

abbrev OriginSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- Local integrability of the singular majorant in dimension d+1. -/
theorem origin_kernel_integrableOn {d : ℕ} {σ : ℝ} (hσ : σ < (d : ℝ) + 1) :
    IntegrableOn (fun y : OriginSpace d => ‖y‖ ^ (-σ))
      (ball (0 : OriginSpace d) 1) := by
  apply (integrableOn_fun_norm_addHaar (E := OriginSpace d) volume
    (f := fun r : ℝ => r ^ (-σ)) (r := 1)).2
  have hexp : -1 < (d : ℝ) - σ := by linarith
  have hrad := (intervalIntegral.integrableOn_Ioo_rpow_iff
    (s := (d : ℝ) - σ) (t := 1) zero_lt_one).2 hexp
  apply hrad.congr_fun _ measurableSet_Ioo
  intro r hr
  change r ^ ((d : ℝ) - σ) =
    r ^ (Module.finrank ℝ (OriginSpace d) - 1) • r ^ (-σ)
  simp only [OriginSpace, finrank_euclideanSpace_fin, Nat.add_sub_cancel,
    smul_eq_mul, sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_natCast]

/-- Absolute integrability of one coordinate term at a fixed time. -/
theorem origin_coordinate_integrable {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) (hU : ∀ y, ‖u y‖ ≤ U) :
    Integrable (fun y : OriginSpace d =>
      (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2))) := by
  let B := ball (0 : OriginSpace d) 1
  let f : OriginSpace d → ℝ := fun y =>
    (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2))
  have hB : MeasurableSet B := measurableSet_ball
  have hcoord (v : OriginSpace d) : |v j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hproj : Continuous (fun y : OriginSpace d => (y j : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hfactor : Measurable (fun y : OriginSpace d =>
      (y j * (u y) j : ℝ) / (‖y‖ ^ (σ + 2))) := by
    have hden : Measurable (fun y : OriginSpace d => ‖y‖ ^ (σ + 2)) := by
      fun_prop
    exact (hproj.mul (hproj.comp hu.continuous)).measurable.div hden
  have hf : AEStronglyMeasurable f volume := by
    have heq : f = fun y => ((y j * (u y) j : ℝ) / ‖y‖ ^ (σ + 2)) * ρ y := by
      funext y
      simp only [f, div_eq_mul_inv]
      ring
    rw [heq]
    exact hfactor.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have hnear : IntegrableOn f B := by
    have hmajor : IntegrableOn (fun y : OriginSpace d =>
        ((K : ℝ) * M) * ‖y‖ ^ (-σ)) B :=
      (origin_kernel_integrableOn (d := d) hdim).const_mul _
    apply Integrable.mono' hmajor hf.restrict
    filter_upwards with y
    rw [Real.norm_eq_abs]
    by_cases hy : y = 0
    · subst y
      have hM0 : 0 ≤ M := (abs_nonneg (ρ 0)).trans (hM 0)
      simpa [f] using (mul_nonneg (mul_nonneg K.coe_nonneg hM0)
        (Real.rpow_nonneg (norm_nonneg (0 : OriginSpace d)) (-σ)))
    · have hLip : ‖u y‖ ≤ (K : ℝ) * ‖y‖ := by
        simpa [hu0, dist_zero_right] using hu.dist_le_mul y 0
      exact origin_integrand_near_bound (norm_pos_iff.mpr hy)
        (hcoord y) ((hcoord (u y)).trans hLip) (hM y)
  have hfar : IntegrableOn f Bᶜ := by
    have hmajor : IntegrableOn (fun y => U * |ρ y|) Bᶜ :=
      (hρ.abs.const_mul U).integrableOn
    apply Integrable.mono' hmajor hf.restrict
    filter_upwards [ae_restrict_mem hB.compl] with y hy
    have hr : 1 ≤ ‖y‖ := by
      simpa [B, mem_ball, dist_zero_right] using hy
    rw [Real.norm_eq_abs]
    exact origin_integrand_far_bound hr hσ (hcoord y)
      ((hcoord (u y)).trans (hU y))
  exact integrableOn_univ.mp (by simpa using hnear.union hfar)

end EAS
