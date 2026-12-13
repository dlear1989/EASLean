import EAS.OriginAssembly
import EAS.SingularConvolution

namespace EAS.OriginFluxBound

open MeasureTheory
open scoped NNReal

noncomputable def term {d : ℕ} (j : Fin (d + 1)) (σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d) (y : OriginSpace d) : ℝ :=
  (y j * (u y) j) * ρ y / ‖y‖ ^ (σ + 2)

/-- The velocity zero cancels the apparent extra singularity at all radii. -/
theorem term_abs_le {d : ℕ} {σ : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hu : LipschitzWith K u) (hu0 : u 0 = 0)
    (y : OriginSpace d) :
    |term j σ ρ u y| ≤ (K : ℝ) * ‖y‖ ^ (-σ) * |ρ y| := by
  by_cases hy : y = 0
  · subst y
    simp only [term, PiLp.zero_apply, zero_mul, zero_div, abs_zero]
    positivity
  · have hcoord (v : OriginSpace d) : |v j| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hvel : ‖u y‖ ≤ (K : ℝ) * ‖y‖ := by
      simpa [hu0, dist_zero_right] using hu.dist_le_mul y 0
    calc
      _ ≤ ((K : ℝ) * |ρ y|) * ‖y‖ ^ (-σ) :=
        EAS.origin_integrand_near_bound (norm_pos_iff.mpr hy) (hcoord y)
          ((hcoord (u y)).trans hvel) (le_refl _)
      _ = _ := by ring

/-- Absolute spatial integral control, also suitable for a space-time
Fubini argument. No bounded-velocity tail assumption is needed here. -/
theorem integral_abs_bound {d : ℕ} {σ M : ℝ} {K : ℝ≥0}
    {ρ : OriginSpace d → ℝ} {u : OriginSpace d → OriginSpace d}
    (j : Fin (d + 1)) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hu : LipschitzWith K u) (hu0 : u 0 = 0) :
    Integrable (term j σ ρ u) ∧
      (∫ y, |term j σ ρ u y|) ≤
        (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
  have hk := EAS.origin_convolution_integrable hσ hdim hρ.abs
    (fun y => by simpa only [abs_abs] using hM y)
  have hm : AEStronglyMeasurable (term j σ ρ u) volume := by
    have hc : Continuous (fun y : OriginSpace d => (y j : ℝ)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hf : Measurable (fun y : OriginSpace d => (y j * (u y) j) / ‖y‖ ^ (σ + 2)) := by
      apply Measurable.div
      · exact (hc.mul (hc.comp hu.continuous)).measurable
      · fun_prop
    convert hf.aestronglyMeasurable.mul hρ.aestronglyMeasurable using 1
    funext y
    dsimp only [term, Pi.mul_apply]
    ring
  have hi : Integrable (term j σ ρ u) :=
    (hk.const_mul (K : ℝ)).mono' hm (Filter.Eventually.of_forall (fun y => by
      simpa only [Real.norm_eq_abs, mul_assoc] using term_abs_le j hu hu0 y))
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, (K : ℝ) * (‖y‖ ^ (-σ) * |ρ y|) := by
      apply integral_mono hi.abs (hk.const_mul _)
      intro y
      simpa only [mul_assoc] using term_abs_le j hu hu0 y
    _ = (K : ℝ) * ∫ y, ‖y‖ ^ (-σ) * |ρ y| := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (EAS.SingularConvolution.origin_abs_bound hσ hdim hρ hM) K.coe_nonneg

end EAS.OriginFluxBound

#print axioms EAS.OriginFluxBound.integral_abs_bound
