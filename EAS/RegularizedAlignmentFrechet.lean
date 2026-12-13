import EAS.RegularizedKernelContinuity
import EAS.RegularizedAlignment

namespace EAS.RegularizedAlignmentFrechet

open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace

noncomputable def integrand {d : ℕ} (ε σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ) (x y : OriginSpace d) : OriginSpace d →L[ℝ] ℝ :=
  ρ y • ((v y - v x) • fderiv ℝ (EAS.RegularizedKernel.kernel ε σ) (x - y) -
    EAS.RegularizedKernel.kernel ε σ (x - y) • Dv x)

/-- The genuine full derivative before integration, with the velocity
increment retained in its singular-kernel term. -/
theorem hasFDerivAt_integrand {d : ℕ} {ε σ : ℝ} (hε : 0 < ε)
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hv : ∀ x, HasFDerivAt v (Dv x) x) (x y : OriginSpace d) :
    HasFDerivAt (fun z => EAS.RegularizedAlignment.integrand ε σ ρ v z y)
      (integrand ε σ ρ v Dv x y) x := by
  have hk := ((EAS.OriginDensityTest.kernel_smooth (d := d) hε σ).differentiable
    (by simp) (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have h := (hk.mul ((hasFDerivAt_const (v y) x).sub (hv x))).mul_const (ρ y)
  convert h using 1 <;> ext z <;>
    simp only [integrand, EAS.RegularizedAlignment.integrand, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply, zero_sub, zero_apply, smul_eq_mul, Function.comp_apply, id_eq, Pi.sub_apply, Pi.mul_apply] <;> ring

/-- Fixed-epsilon domination of the full operator-valued derivative. -/
theorem norm_bound {d : ℕ} {ε σ C U K : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hb : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hU : ∀ y, |v y| ≤ U) (hK : ∀ y, ‖Dv y‖ ≤ K) (x y : OriginSpace d) :
    ‖integrand ε σ ρ v Dv x y‖ ≤
      (EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * K) * |ρ y| := by
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU x)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x)
  have hinc : |v y - v x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hU y, hU x])
  have hB : 0 ≤ EAS.RegularizedKernel.derivativeBound ε σ C := by
    unfold EAS.RegularizedKernel.derivativeBound
    positivity
  have hd := EAS.RegularizedKernel.fderiv_norm_le hε hσ hC hb (x - y)
  have hk := EAS.RegularizedKernel.kernel_abs_le hε hσ (x - y)
  unfold integrand
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |ρ y| * (‖(v y - v x) • fderiv ℝ (EAS.RegularizedKernel.kernel ε σ) (x - y)‖ +
        ‖EAS.RegularizedKernel.kernel ε σ (x - y) • Dv x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ = |ρ y| * (|v y - v x| * ‖fderiv ℝ (EAS.RegularizedKernel.kernel ε σ) (x - y)‖ +
        |EAS.RegularizedKernel.kernel ε σ (x - y)| * ‖Dv x‖) := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |ρ y| * ((2 * U) * EAS.RegularizedKernel.derivativeBound ε σ C + ε ^ (-σ) * K) := by
      gcongr
      exact hK x
    _ = _ := by ring

/-- The regularized alignment has a genuine Frechet derivative. All
operator-valued domination follows from L1 density and the C_b^1 velocity. -/
theorem derivative {d : ℕ} {ε σ C U K : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hb : ∀ z : OriginSpace d, ‖fderiv ℝ (EAS.AlignmentCutoffs.profile d) z‖ ≤ C)
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hρ : Integrable ρ) (hv : ∀ x, HasFDerivAt v (Dv x) x)
    (hU : ∀ y, |v y| ≤ U) (hK : ∀ y, ‖Dv y‖ ≤ K) (x : OriginSpace d) :
    Integrable (integrand ε σ ρ v Dv x) ∧
      HasFDerivAt (EAS.RegularizedAlignment.alignment ε σ ρ v)
        (∫ y, integrand ε σ ρ v Dv x y) x := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr (fun z => (hv z).continuousAt)
  have hkc := EAS.RegularizedKernel.kernel_continuous (d := d) (σ := σ) hε
  have hks : ContDiff ℝ 1 (EAS.RegularizedKernel.kernel (d := d) ε σ) :=
    (EAS.OriginDensityTest.kernel_smooth hε σ).of_le (by simp)
  have hDkc := hks.continuous_fderiv one_ne_zero
  have hm (z : OriginSpace d) : AEStronglyMeasurable
      (EAS.RegularizedAlignment.integrand ε σ ρ v z) volume :=
    (((hkc.comp (continuous_const.sub continuous_id)).mul (hvc.sub continuous_const)).aestronglyMeasurable).mul hρ.aestronglyMeasurable
  have hDm : AEStronglyMeasurable (integrand ε σ ρ v Dv x) volume :=
    hρ.aestronglyMeasurable.smul
      ((((hvc.sub continuous_const).smul (hDkc.comp (continuous_const.sub continuous_id))).sub
        ((hkc.comp (continuous_const.sub continuous_id)).smul continuous_const)).aestronglyMeasurable)
  have hi : Integrable (EAS.RegularizedAlignment.integrand ε σ ρ v x) := by
    apply (hρ.abs.const_mul (ε ^ (-σ) * (2 * U))).mono' (hm x)
    filter_upwards with y
    have hinc : |v y - v x| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hU y, hU x])
    simp only [EAS.RegularizedAlignment.integrand, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (EAS.RegularizedKernel.kernel_abs_le hε hσ (x - y)) hinc
        (abs_nonneg _) (Real.rpow_nonneg hε.le _)) (abs_nonneg _)
  constructor
  · apply (hρ.abs.const_mul
      (EAS.RegularizedKernel.derivativeBound ε σ C * (2 * U) + ε ^ (-σ) * K)).mono' hDm
    exact Filter.Eventually.of_forall (fun y => norm_bound hε hσ hC hb ρ v Dv hU hK x y)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (μ := volume)
      (F := fun z y => EAS.RegularizedAlignment.integrand ε σ ρ v z y)
      (F' := fun z y => integrand ε σ ρ v Dv z y) Filter.univ_mem
      (Filter.Eventually.of_forall hm) hi hDm
      (Filter.Eventually.of_forall (fun y z _ => norm_bound hε hσ hC hb ρ v Dv hU hK z y))
      (hρ.abs.const_mul _) (Filter.Eventually.of_forall (fun y z _ => hasFDerivAt_integrand hε ρ v Dv hv z y))

end EAS.RegularizedAlignmentFrechet

#print axioms EAS.RegularizedAlignmentFrechet.derivative
