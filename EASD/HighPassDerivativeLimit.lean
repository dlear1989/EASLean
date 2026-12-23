import EASD.ControlledHighPass
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace Filter
open scoped ENNReal SchwartzMap Convolution Sobolev Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Weak-derivative uniqueness identifies the exact derivative error of a graph
whose base is the original datum minus its low-pass convolution. -/
theorem highpass_derivative_complement {n k : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) {R : ℝ} (hR : 0 < R)
    (H : W^{k,2}(ℝ^n))
    (hsplit : (u : Point n → ℝ) =ᵐ[volume] fun x =>
      ((lowPassKernel K R) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x + baseRepresentative H x)
    (α : List (Fin n)) (hαk : α.length ≤ k) (d : Point n → ℝ)
    (hd : HasWeakDerivativeOn Set.univ α u d) :
    (H.val (derivIndexOfList α hαk) : Point n → ℝ) =ᵐ[volume] fun x => d x -
      PDE.iteratedPartialDeriv α ((lowPassKernel K R)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x := by
  have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)
  have hs : ContDiff ℝ (⊤ : ℕ∞) ((lowPassKernel K R)
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) := by
    rw [← lowPassSchwartz_coe K hR]
    exact SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (lowPassSchwartz K hR) hw
  have hsum := hasWeakDerivativeOn_add (hasWeakDerivativeOn_iteratedPartialDeriv hs α)
    (H.property.hasWeakDerivativeOn_list α hαk)
  have hb : (fun x => ((lowPassKernel K R)
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x + baseRepresentative H x)
      =ᵐ[domainMeasure n Set.univ] u := by
    simpa only [domainMeasure, Measure.restrict_univ] using hsplit.symm
  have he : d =ᵐ[volume] fun x =>
      PDE.iteratedPartialDeriv α ((lowPassKernel K R)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x +
          H.val (derivIndexOfList α hαk) x := by
    have hu := hd.unique_ae isOpen_univ (hsum.congr_ae hb Filter.EventuallyEq.rfl)
    simp only [domainMeasure, Measure.restrict_univ] at hu
    filter_upwards [hu] with x hx
    exact hx
  filter_upwards [he] with x hx
  change d x = _ + _ at hx
  linarith

/-- Derivatives of the controlled high-pass graphs converge in measure on the
whole space. Uniform decay of the low part avoids any finite-volume assumption. -/
theorem highpass_derivative_tendstoInMeasure {n k : ℕ} (K : 𝓢(Point n, ℝ))
    (u : Lp ℝ ∞ (volume : Measure (Point n))) (H : ℕ → W^{k,2}(ℝ^n))
    (hsplit : ∀ i : ℕ, (u : Point n → ℝ) =ᵐ[volume] fun x =>
      ((lowPassKernel K ((i : ℝ) + 1)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x +
        baseRepresentative (H i) x)
    (α : List (Fin n)) (hα : 0 < α.length) (hαk : α.length ≤ k) (d : Point n → ℝ)
    (hd : HasWeakDerivativeOn Set.univ α u d) :
    TendstoInMeasure volume
      (fun i => (H i).val (derivIndexOfList α hαk)) atTop d := by
  have he (i : ℕ) := highpass_derivative_complement K u
    (by positivity : 0 < (i : ℝ) + 1) (H i) (hsplit i) α hαk d hd
  have hR : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hu := hR.eventually (lowPass_convolution_derivative_uniform_zero K u α hα hε)
  apply tendsto_const_nhds.congr'
  filter_upwards [hu] with i hi
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he i] with x hx
  change ¬ ε ≤ ‖(H i).val (derivIndexOfList α hαk) x - d x‖
  rw [hx, sub_sub_cancel_left, norm_neg]
  exact not_le.mpr (hi x)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.highpass_derivative_complement
#print axioms EAS.HomogeneousInterpolation.highpass_derivative_tendstoInMeasure
