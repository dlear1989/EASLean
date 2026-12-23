import EASD.HomogeneousLocalDerivatives
import PDE.FDeriv.PartialDeriv.Dilation
import PDE.DistributionTheory.Schwartz.PartialDerivative
import PDE.Analysis.MeasureTheory.Lp.Composition.DilationHomogeneous

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace EAS.HomogeneousInterpolation
noncomputable section

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The physical low-pass kernel at spatial radius R. -/
def lowPassKernel {n : ℕ} (K : 𝓢(Point n, ℝ)) (R : ℝ) (x : Point n) : ℝ :=
  R⁻¹ ^ n * K (R⁻¹ • x)

/-- Every derivative word acquires its exact homogeneous scale factor. -/
theorem lowPassKernel_partial {n : ℕ} (K : 𝓢(Point n, ℝ)) (R : ℝ)
    (α : List (Fin n)) (x : Point n) :
    PDE.iteratedPartialDeriv α (lowPassKernel K R) x =
      R⁻¹ ^ (n + α.length) * PDE.iteratedPartialDeriv α K (R⁻¹ • x) := by
  calc
    _ = R⁻¹ ^ n * PDE.iteratedPartialDeriv α (fun y => K (R⁻¹ • y)) x := by
      change PDE.iteratedPartialDeriv α ((R⁻¹ ^ n) • (fun y => K (R⁻¹ • y))) x = _
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun
        (PDE.iteratedPartialDeriv_const_smul (R⁻¹ ^ n) α (fun y => K (R⁻¹ • y))) x
    _ = _ := by
      rw [PDE.iteratedPartialDeriv_comp_const_smul α (K.smooth _) R⁻¹ x,
        ← mul_assoc, ← pow_add]

/-- The L1 derivative norm of the low-pass kernel decays exactly as R^(-|alpha|).
The dimension cancels; no fixed dimension or restriction on the kernel exponent
of the Euler-alignment equation is introduced. -/
theorem lowPassKernel_derivative_lpNorm {n : ℕ} (K : 𝓢(Point n, ℝ))
    {R : ℝ} (hR : 0 < R) (α : List (Fin n)) :
    lpNorm (PDE.iteratedPartialDeriv α (lowPassKernel K R)) 1 volume =
      R⁻¹ ^ α.length * lpNorm (PDE.iteratedPartialDeriv α K) 1 volume := by
  let D : 𝓢(Point n, ℝ) := LineDeriv.iteratedLineDerivOp
    (fun j : Fin α.length => EuclideanSpace.single (α.get j) (1 : ℝ)) K
  have hD : (D : Point n → ℝ) = PDE.iteratedPartialDeriv α K :=
    SchwartzMap.coe_iteratedLineDerivOp α K
  have hm : AEStronglyMeasurable (PDE.iteratedPartialDeriv α K) volume := by
    rw [← hD]
    exact D.continuous.aestronglyMeasurable
  have he := eLpNorm_inv_pow_smul_comp_inv_smul hm hR (n + α.length) 1
  have hfun : PDE.iteratedPartialDeriv α (lowPassKernel K R) =
      fun x => R⁻¹ ^ (n + α.length) • PDE.iteratedPartialDeriv α K (R⁻¹ • x) := by
    funext x
    exact lowPassKernel_partial K R α x
  have hexp : (n : ℝ) / (1 : ℝ≥0∞).toReal - ((n + α.length : ℕ) : ℝ) = -(α.length : ℝ) := by
    simp only [ENNReal.toReal_one, div_one, Nat.cast_add]
    ring
  rw [hexp, Real.rpow_neg hR.le, Real.rpow_natCast, ← inv_pow] at he
  have hre := congrArg ENNReal.toReal he
  rw [hfun]
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ R⁻¹ ^ α.length)] using hre

/-- Nonzero-order derivatives of the expanding low-pass kernel vanish in L1.
This is the kernel-side decay needed in a future controlled high-pass approximation
of the original bounded homogeneous datum. -/
theorem lowPassKernel_derivative_tendsto {n : ℕ} (K : 𝓢(Point n, ℝ))
    (α : List (Fin n)) (hα : 0 < α.length) :
    Tendsto (fun R : ℝ => lpNorm (PDE.iteratedPartialDeriv α (lowPassKernel K R)) 1 volume)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => R⁻¹ ^ α.length * lpNorm (PDE.iteratedPartialDeriv α K) 1 volume)
      atTop (𝓝 0) := by
    simpa only [zero_pow hα.ne', zero_mul] using
      (tendsto_inv_atTop_zero.pow α.length).mul_const (lpNorm (PDE.iteratedPartialDeriv α K) 1 volume)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (lowPassKernel_derivative_lpNorm K hR α).symm

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.lowPassKernel_partial
#print axioms EAS.HomogeneousInterpolation.lowPassKernel_derivative_lpNorm
#print axioms EAS.HomogeneousInterpolation.lowPassKernel_derivative_tendsto
