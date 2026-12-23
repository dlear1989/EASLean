import EASD.LowPassKernelScaling

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap Convolution

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Differentiation of a Schwartz convolution with bounded data falls on the kernel. -/
theorem partial_convolution_bounded {n : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) (i : Fin n) :
    PDE.partialDeriv i (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) =
      (∂[i] K : 𝓢(Point n, ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u := by
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)
  let L := ContinuousLinearMap.mul ℝ ℝ
  let D := SchwartzMap.fderivCLM ℝ (Point n) ℝ K
  funext x
  change (fderiv ℝ (K ⋆[L, volume] u) x) (EuclideanSpace.single i 1) = _
  rw [SchwartzMap.fderiv_convolution L K hw]
  rw [convolution_eq_swap, convolution_eq_swap]
  rw [ContinuousLinearMap.integral_apply
    (SchwartzMap.integrable_kernel (L.precompL (Point n)) D hw x)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (fderiv ℝ K (x - y)) (EuclideanSpace.single i 1) * u y = _
  change _ = (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) K) (x - y) * u y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Every ordered coordinate derivative of the convolution is the corresponding
Schwartz derivative kernel convolved with the original bounded datum. -/
theorem iteratedPartial_convolution_bounded {n : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) (α : List (Fin n)) :
    PDE.iteratedPartialDeriv α (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) =
      (PDE.iteratedPartialDeriv α K) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    let D : 𝓢(Point n, ℝ) := LineDeriv.iteratedLineDerivOp
      (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)) K
    have hD : (D : Point n → ℝ) = PDE.iteratedPartialDeriv α K :=
      SchwartzMap.coe_iteratedLineDerivOp α K
    change PDE.partialDeriv i (PDE.iteratedPartialDeriv α
      (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u)) = _
    rw [ih, ← hD, partial_convolution_bounded D u i]
    congr 1
    rw [SchwartzMap.coe_partialDeriv, hD]
    rfl

/-- The dilated, normalized kernel remains in Schwartz space. -/
def lowPassSchwartz {n : ℕ} (K : 𝓢(Point n, ℝ)) {R : ℝ} (hR : 0 < R) :
    𝓢(Point n, ℝ) :=
  R⁻¹ ^ n • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.smulOfNeZero ℝ (Point n) R⁻¹ (inv_ne_zero hR.ne'))) K

theorem lowPassSchwartz_coe {n : ℕ} (K : 𝓢(Point n, ℝ))
    {R : ℝ} (hR : 0 < R) :
    (lowPassSchwartz K hR : Point n → ℝ) = lowPassKernel K R := rfl

/-- The derivative error is bounded uniformly in space by the decaying L1 kernel norm. -/
theorem lowPass_convolution_derivative_bound {n : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) {R : ℝ} (hR : 0 < R)
    (α : List (Fin n)) (x : Point n) :
    ‖PDE.iteratedPartialDeriv α
      ((lowPassKernel K R) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℝ‖ *
        (R⁻¹ ^ α.length * lpNorm (PDE.iteratedPartialDeriv α K) 1 volume) * ‖u‖ := by
  let Q := lowPassSchwartz K hR
  let D : 𝓢(Point n, ℝ) := LineDeriv.iteratedLineDerivOp
    (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)) Q
  have hD : (D : Point n → ℝ) = PDE.iteratedPartialDeriv α Q :=
    SchwartzMap.coe_iteratedLineDerivOp α Q
  have he : (∫ y, ‖D y‖) = R⁻¹ ^ α.length *
      lpNorm (PDE.iteratedPartialDeriv α K) 1 volume := by
    rw [← lpNorm_one_eq_integral_norm D.continuous.aestronglyMeasurable, hD]
    exact lowPassKernel_derivative_lpNorm K hR α
  rw [← lowPassSchwartz_coe K hR, iteratedPartial_convolution_bounded, ← hD]
  simpa only [he] using EAS.FrequencyDecomposition.convolution_bound
    (ContinuousLinearMap.mul ℝ ℝ) D u x

/-- Each positive-order derivative of the expanding low-pass part tends uniformly
to zero, even when the bounded datum is not globally square integrable. -/
theorem lowPass_convolution_derivative_uniform_zero {n : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) (α : List (Fin n))
    (hα : 0 < α.length) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Point n,
      ‖PDE.iteratedPartialDeriv α
        ((lowPassKernel K R) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x‖ < ε := by
  have ht := ((lowPassKernel_derivative_tendsto K α hα).const_mul
    ‖ContinuousLinearMap.mul ℝ ℝ‖).mul_const ‖u‖
  simp only [mul_zero, zero_mul] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp ht).2 ε hε] with R hR he
  intro x
  exact (lowPass_convolution_derivative_bound K u hR α x).trans_lt
    (by simpa only [lowPassKernel_derivative_lpNorm K hR α] using he)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.partial_convolution_bounded
#print axioms EAS.HomogeneousInterpolation.iteratedPartial_convolution_bounded

#print axioms EAS.HomogeneousInterpolation.lowPassSchwartz_coe
#print axioms EAS.HomogeneousInterpolation.lowPass_convolution_derivative_bound
#print axioms EAS.HomogeneousInterpolation.lowPass_convolution_derivative_uniform_zero
