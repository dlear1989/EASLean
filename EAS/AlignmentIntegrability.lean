import EAS.SingularConvolution

namespace EAS.AlignmentIntegrability

open MeasureTheory
open scoped NNReal

/-- One scalar component of the alignment operator. -/
noncomputable def alignment {d : ℕ} (σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (x : OriginSpace d) : ℝ :=
  ∫ y, ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y

/-- The singular term in a coordinate derivative of the alignment operator. -/
noncomputable def gradientTerm {d : ℕ} (i : Fin (d + 1)) (σ : ℝ)
    (ρ v : OriginSpace d → ℝ) (x y : OriginSpace d) : ℝ :=
  ((x i - y i) * (v y - v x)) * ρ y / (‖x - y‖ ^ (σ + 2))

/-- Retaining the velocity increment cancels two powers of the distance.
The estimate is global, not only near the singularity. -/
theorem gradientTerm_abs_le {d : ℕ} (i : Fin (d + 1)) (σ : ℝ)
    (ρ v : OriginSpace d → ℝ) {K : ℝ≥0} (hv : LipschitzWith K v)
    (x y : OriginSpace d) :
    |gradientTerm i σ ρ v x y| ≤
      (K : ℝ) * ‖x - y‖ ^ (-σ) * |ρ y| := by
  by_cases hxy : x = y
  · subst y
    simp only [gradientTerm, sub_self, zero_mul, zero_div, abs_zero]
    positivity
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hcoord : |x i - y i| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    have hinc : |v y - v x| ≤ (K : ℝ) * ‖x - y‖ := by
      have h := hv.dist_le_mul y x
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h
      exact h
    calc
      _ ≤ ((K : ℝ) * |ρ y|) * ‖x - y‖ ^ (-σ) :=
        EAS.origin_integrand_near_bound hr hcoord hinc (le_refl |ρ y|)
      _ = _ := by ring

/-- Absolute convergence of the derivative's singular integral throughout
0 ≤ σ < n. No derivative of the kernel is integrated by itself. -/
theorem gradientTerm_integrable {d : ℕ} {σ M : ℝ}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ} {K : ℝ≥0}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (x : OriginSpace d) :
    Integrable (gradientTerm i σ ρ v x) := by
  have hvc := hv.continuous
  have hk : Measurable (fun y : OriginSpace d =>
      ((x i - y i) * (v y - v x)) / (‖x - y‖ ^ (σ + 2))) := by
    fun_prop
  have hm : AEStronglyMeasurable (gradientTerm i σ ρ v x) volume := by
    have heq : gradientTerm i σ ρ v x = fun y =>
        (((x i - y i) * (v y - v x)) / (‖x - y‖ ^ (σ + 2))) * ρ y := by
      funext y
      dsimp only [gradientTerm]
      ring
    rw [heq]
    exact hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have hi : Integrable (fun y => (K : ℝ) * (‖x - y‖ ^ (-σ) * |ρ y|)) :=
    (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ.abs
      (fun y => by simpa only [abs_abs] using hM y) x).const_mul (K : ℝ)
  apply hi.mono' hm
  filter_upwards with y
  simpa only [Real.norm_eq_abs, mul_assoc] using gradientTerm_abs_le i σ ρ v hv x y

/-- Bounded velocity and the singular convolution bound give absolute
convergence of the alignment term. -/
theorem alignment_integrable {d : ℕ} {σ M U : ℝ}
    {ρ v : OriginSpace d → ℝ} {K : ℝ≥0}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U) (x : OriginSpace d) :
    Integrable (fun y => ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y) := by
  have hbounded : ∀ᵐ y ∂volume, ‖v y - v x‖ ≤ 2 * U := by
    filter_upwards with y
    calc
      _ ≤ ‖v y‖ + ‖v x‖ := norm_sub_le _ _
      _ ≤ _ := by simpa only [Real.norm_eq_abs, two_mul] using add_le_add (hU y) (hU x)
  have hi := (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x).mul_bdd
    (hv.continuous.sub continuous_const).aestronglyMeasurable hbounded
  convert hi using 1
  funext y
  change ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y =
    ‖x - y‖ ^ (-σ) * ρ y * (v y - v x)
  ring

/-- A spatially uniform estimate for the singular derivative term. -/
theorem gradient_integral_bound {d : ℕ} {σ M : ℝ}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ} {K : ℝ≥0}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (x : OriginSpace d) :
    |∫ y, gradientTerm i σ ρ v x y| ≤
      (K : ℝ) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
  have hi := gradientTerm_integrable i hσ hdim hρ hM hv x
  have hk := (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ.abs
    (fun y => by simpa only [abs_abs] using hM y) x).const_mul (K : ℝ)
  calc
    _ ≤ ∫ y, ‖gradientTerm i σ ρ v x y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (K : ℝ) * (‖x - y‖ ^ (-σ) * |ρ y|) := by
      apply integral_mono hi.norm hk
      intro y
      simpa only [Real.norm_eq_abs, mul_assoc] using gradientTerm_abs_le i σ ρ v hv x y
    _ = (K : ℝ) * ∫ y, ‖x - y‖ ^ (-σ) * |ρ y| := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (EAS.SingularConvolution.uniform_abs_bound hσ hdim hρ hM x) K.coe_nonneg

end EAS.AlignmentIntegrability

#print axioms EAS.AlignmentIntegrability.gradientTerm_abs_le
#print axioms EAS.AlignmentIntegrability.gradientTerm_integrable
#print axioms EAS.AlignmentIntegrability.alignment_integrable
#print axioms EAS.AlignmentIntegrability.gradient_integral_bound
