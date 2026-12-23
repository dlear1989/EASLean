import EASD.RealLowCutoffGradient
import EASD.HighDensityCommutator
import EASD.HomogeneousUniformBridge

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Convolution SchwartzMap Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual weak gradient coordinate of the real high graph is controlled
by the original weak gradient. The graph is any representative of the exact
physical high cutoff, so this applies to QuantitativeFrequencySplit. -/
theorem real_high_graph_gradient_bound {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (χ : 𝓢(Point n, ℂ))
    (U : VelocitySpace n (k + 1) ℝ) (H : W^{k+1,2}(ℝ^n))
    (hH : baseRepresentative H =ᵐ[volume] fun x => U.val.1 x -
      realLowCutoff χ (Complex.ofRealCLM.compLp U.val.1) x) (i : Fin n) :
    ‖homogeneousGradientBaseCLM hk i
      (densityHomogeneousClass (by push_cast; linarith) H)‖ ≤
      (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖)) *
        ‖homogeneousGradientBaseCLM hk i U‖ := by
  let uc := Complex.ofRealCLM.compLp U.val.1
  let g := homogeneousGradientBaseCLM hk i U
  let gc := Complex.ofRealCLM.compLp g
  have hw : VectorValued.HasWeakDerivativeOn ⊤ [i] uc gc :=
    mapped_weak_derivative Complex.ofRealCLM U.val.1 g [i]
      (VectorValued.hasWeakDerivativeOn_real_iff.mpr (homogeneousGradientBaseCLM_weak hk i U))
  obtain ⟨q, hq, hn⟩ := highCutoffClass_derivative_bound χ i uc gc hw
  have hqw := bounded_complex_weak_of_tempered [i] (uc - lowCutoffClass χ uc) q (by simpa using hq)
  have hm : (n : ℝ) < 2 * (k + 1 : ℕ) := by push_cast; linarith
  let V := densityHomogeneousClass hm H
  have hb : (fun x => ((uc - lowCutoffClass χ uc : Lp ℂ ∞ volume) x).re) =ᵐ[volume] V.val.1 := by
    filter_upwards [Lp.coeFn_sub uc (lowCutoffClass χ uc),
      Complex.ofRealCLM.coeFn_compLp U.val.1, lowCutoffClass_ae χ uc,
      hH, densityBoundedClass_ae hm H] with x hx hux hlx hhx hvx
    change ((uc - lowCutoffClass χ uc : Lp ℂ ∞ volume) x).re = densityBoundedClass hm H x
    rw [hx, Pi.sub_apply, Complex.sub_re, hlx]
    change uc x = (U.val.1 x : ℂ) at hux
    rw [hux]
    change U.val.1 x - realLowCutoff χ uc x = _
    exact hhx.symm.trans hvx
  have hd : (homogeneousGradientBaseCLM hk i V : Point n → ℝ) =ᵐ[volume] fun x => (q x).re := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      (homogeneousGradientBaseCLM_weak hk i V).unique_ae isOpen_univ
        (hqw.1.congr_ae (by simpa only [domainMeasure, Measure.restrict_univ] using hb)
          Filter.EventuallyEq.rfl)
  have he : homogeneousGradientBaseCLM hk i V = Complex.reCLM.compLp q := by
    apply Lp.ext
    filter_upwards [hd, Complex.reCLM.coeFn_compLp q] with x hx hy
    exact hx.trans hy.symm
  change ‖homogeneousGradientBaseCLM hk i V‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖q‖ := by simpa using Complex.reCLM.norm_compLp_le q
    _ ≤ (1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖)) * ‖gc‖ := hn
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa [gc] using Complex.ofRealCLM.norm_compLp_le g)
      (by positivity)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.real_high_graph_gradient_bound
