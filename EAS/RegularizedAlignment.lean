import EAS.RegularizedKernelBounds

namespace EAS.RegularizedAlignment

open MeasureTheory Set Filter
open scoped NNReal

noncomputable def axis {d : ℕ} (i : Fin (d + 1)) (x : OriginSpace d) (s : ℝ) : OriginSpace d :=
  x + s • EuclideanSpace.single i 1

noncomputable def integrand {d : ℕ} (ε σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (x y : OriginSpace d) : ℝ :=
  EAS.RegularizedKernel.kernel ε σ (x - y) * (v y - v x) * ρ y

noncomputable def alignment {d : ℕ} (ε σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (x : OriginSpace d) : ℝ := ∫ y, integrand ε σ ρ v x y

noncomputable def derivativeIntegrand {d : ℕ} (i : Fin (d + 1)) (ε σ : ℝ)
    (ρ v : OriginSpace d → ℝ) (x : OriginSpace d) (dv : ℝ) (y : OriginSpace d) : ℝ :=
  (EAS.RegularizedKernel.directionalDerivative ε σ (x - y) (EuclideanSpace.single i 1) *
      (v y - v x) - EAS.RegularizedKernel.kernel ε σ (x - y) * dv) * ρ y

private theorem increment_bound {d : ℕ} {U : ℝ} {v : OriginSpace d → ℝ}
    (hU : ∀ y, |v y| ≤ U) (x y : OriginSpace d) : |v y - v x| ≤ 2 * U :=
  (abs_sub _ _).trans (by linarith [hU y, hU x])

private theorem value_bound {d : ℕ} {ε σ U : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    (ρ v : OriginSpace d → ℝ) (hU : ∀ y, |v y| ≤ U) (x y : OriginSpace d) :
    ‖integrand ε σ ρ v x y‖ ≤ (ε ^ (-σ) * (2 * U)) * |ρ y| := by
  dsimp only [integrand]
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (EAS.RegularizedKernel.kernel_abs_le hε hσ (x - y))
      (increment_bound hU x y) (abs_nonneg _) (Real.rpow_nonneg hε.le _)) (abs_nonneg _)

/-- A fixed-ε integrable bound for the differentiated integrand. -/
theorem derivativeIntegrand_bound {d : ℕ} {ε σ C U K : ℝ}
    (i : Fin (d + 1)) (hε : 0 < ε) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (_hK : 0 ≤ K)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (ρ v : OriginSpace d → ℝ) (hU : ∀ y, |v y| ≤ U)
    (x y : OriginSpace d) (dv : ℝ) (hDv : |dv| ≤ K) :
    ‖derivativeIntegrand i ε σ ρ v x dv y‖ ≤
      (EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * K) * |ρ y| := by
  have hB0 : 0 ≤ EAS.RegularizedKernel.derivativeBound ε σ C := by
    dsimp only [EAS.RegularizedKernel.derivativeBound]
    positivity
  have hD : |EAS.RegularizedKernel.directionalDerivative ε σ (x - y)
      (EuclideanSpace.single i 1)| ≤ EAS.RegularizedKernel.derivativeBound ε σ C := by
    simpa using EAS.RegularizedKernel.directionalDerivative_abs_le hε hσ hC0 hC
      (x - y) (EuclideanSpace.single i (1 : ℝ))
  have hmain : |EAS.RegularizedKernel.directionalDerivative ε σ (x - y)
      (EuclideanSpace.single i 1) * (v y - v x) -
      EAS.RegularizedKernel.kernel ε σ (x - y) * dv| ≤
      EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * K := by
    calc
      _ ≤ |EAS.RegularizedKernel.directionalDerivative ε σ (x - y)
          (EuclideanSpace.single i 1) * (v y - v x)| +
          |EAS.RegularizedKernel.kernel ε σ (x - y) * dv| := abs_sub _ _
      _ = |EAS.RegularizedKernel.directionalDerivative ε σ (x - y)
          (EuclideanSpace.single i 1)| * |v y - v x| +
          |EAS.RegularizedKernel.kernel ε σ (x - y)| * |dv| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul hD (increment_bound hU x y) (abs_nonneg _) hB0)
        (mul_le_mul (EAS.RegularizedKernel.kernel_abs_le hε hσ (x - y)) hDv
          (abs_nonneg _) (Real.rpow_nonneg hε.le _))
  dsimp only [derivativeIntegrand]
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hmain (abs_nonneg _)

/-- Ordinary differentiation under the integral for the regularized
operator. All bounds are derived from L¹ density and bounded velocity
and directional derivative; no singular interchange is assumed. -/
theorem derivative_along_axis {d : ℕ} {ε σ C U K : ℝ}
    (i : Fin (d + 1)) (hε : 0 < ε) (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hK : 0 ≤ K)
    (hC : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (ρ v : OriginSpace d → ℝ) (hρ : Integrable ρ) (hv : Continuous v)
    (hU : ∀ y, |v y| ≤ U) (x : OriginSpace d) (dv : ℝ → ℝ)
    (hvD : ∀ s, HasDerivAt (fun r => v (axis i x r)) (dv s) s)
    (hDv : ∀ s, |dv s| ≤ K) (t : ℝ) :
    Integrable (derivativeIntegrand i ε σ ρ v (axis i x t) (dv t)) ∧
      HasDerivAt (fun s => alignment ε σ ρ v (axis i x s))
        (∫ y, derivativeIntegrand i ε σ ρ v (axis i x t) (dv t) y) t := by
  have hU0 : 0 ≤ U := (abs_nonneg (v x)).trans (hU x)
  have hk := EAS.RegularizedKernel.kernel_measurable (d := d) ε σ
  have hd := EAS.RegularizedKernel.directionalDerivative_measurable ε σ
    (EuclideanSpace.single i (1 : ℝ))
  have hFm (s : ℝ) : AEStronglyMeasurable (integrand ε σ ρ v (axis i x s)) volume :=
    (((hk.comp (measurable_const.sub measurable_id)).mul
      (hv.measurable.sub measurable_const)).aestronglyMeasurable).mul hρ.aestronglyMeasurable
  have hDm (s : ℝ) : AEStronglyMeasurable
      (derivativeIntegrand i ε σ ρ v (axis i x s) (dv s)) volume :=
    ((((hd.comp (measurable_const.sub measurable_id)).mul
      (hv.measurable.sub measurable_const)).sub
      ((hk.comp (measurable_const.sub measurable_id)).mul measurable_const)).aestronglyMeasurable).mul
        hρ.aestronglyMeasurable
  have hFi : Integrable (integrand ε σ ρ v (axis i x t)) :=
    (hρ.abs.const_mul (ε ^ (-σ) * (2 * U))).mono' (hFm t)
      (Filter.Eventually.of_forall (fun y => value_bound hε hσ ρ v hU (axis i x t) y))
  have hder (s : ℝ) (y : OriginSpace d) :
      HasDerivAt (fun r => integrand ε σ ρ v (axis i x r) y)
        (derivativeIntegrand i ε σ ρ v (axis i x s) (dv s) y) s := by
    have hp : HasDerivAt (fun r : ℝ => axis i x r - y) (EuclideanSpace.single i 1) s := by
      simpa [axis] using ((hasDerivAt_const s x).add
        ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ)))).sub_const y
    have h := ((EAS.RegularizedKernel.along_curve (σ := σ) hε hp).mul
      ((hasDerivAt_const s (v y)).sub (hvD s))).mul_const (ρ y)
    convert h using 1
    · ext r
      rfl
    · dsimp only [derivativeIntegrand, Pi.sub_apply]
      ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := t) (s := Set.univ)
    (F := fun s y => integrand ε σ ρ v (axis i x s) y)
    (F' := fun s y => derivativeIntegrand i ε σ ρ v (axis i x s) (dv s) y)
    (bound := fun y =>
      (EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * K) * |ρ y|)
    Filter.univ_mem (Filter.Eventually.of_forall hFm) hFi (hDm t)
    (Filter.Eventually.of_forall (fun y s _ =>
      derivativeIntegrand_bound i hε hσ hC0 hK hC ρ v hU (axis i x s) y (dv s) (hDv s)))
    (hρ.abs.const_mul _)
    (Filter.Eventually.of_forall (fun y s _ => hder s y))

end EAS.RegularizedAlignment

#print axioms EAS.RegularizedAlignment.derivative_along_axis
