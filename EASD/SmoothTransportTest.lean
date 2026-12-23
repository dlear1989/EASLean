import EASD.TransportSplits
import EASD.MixedPairing

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Testing a continuous field against a smooth compact test is integrable. -/
theorem test_mul_integrable {n : ℕ} (φ : EAS.MixedSobolev.Test n) {f : Point n → ℝ}
    (hf : Continuous f) : Integrable (fun x => φ x * f x) := by
  exact (φ.contDiff.continuous.mul hf).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

/-- Integration by parts with the full derivative word, in the distributional orientation. -/
theorem smooth_derivative_test {n : ℕ} (f : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (α : List (Fin n)) (φ : EAS.MixedSobolev.Test n) :
    (∫ x, φ x * PDE.iteratedPartialDeriv α f x) =
      (-1 : ℝ) ^ α.length * ∫ x, PDE.iteratedPartialDeriv α φ.toFun x * f x := by
  have hw := (hasWeakDerivativeOn_iteratedPartialDeriv hf α).integral_identity φ (Set.subset_univ _)
  have he : (∫ x, PDE.iteratedPartialDeriv α φ.toFun x * f x) =
      (-1 : ℝ) ^ α.length * ∫ x, φ x * PDE.iteratedPartialDeriv α f x := by
    simp only [domainMeasure, Measure.restrict_univ] at hw
    change (∫ x, f x * PDE.iteratedPartialDeriv α φ.toFun x) =
      (-1 : ℝ) ^ α.length * ∫ x, PDE.iteratedPartialDeriv α f x * φ x at hw
    simpa only [mul_comm] using hw
  have hs : ((-1 : ℝ) ^ α.length) * ((-1 : ℝ) ^ α.length) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (((-1 : ℝ) ^ α.length) * ((-1 : ℝ) ^ α.length)) *
        ∫ x, φ x * PDE.iteratedPartialDeriv α f x := by rw [hs, one_mul]
    _ = (-1 : ℝ) ^ α.length * (((-1 : ℝ) ^ α.length) *
        ∫ x, φ x * PDE.iteratedPartialDeriv α f x) := by ring
    _ = _ := by rw [← he]

/-- Testing coefficient times the first derivative of q: all derivatives are
transferred onto the compact test and the coefficient. -/
theorem smooth_transport_first_test {n : ℕ} (f q : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (j : Fin n) (φ : EAS.MixedSobolev.Test n) :
    (∫ x, φ x * (f x * PDE.partialDeriv j q x)) =
      -(∫ x, φ x * (PDE.partialDeriv j f x * q x)) -
        ∫ x, PDE.partialDeriv j φ.toFun x * (f x * q x) := by
  let ψ : EAS.MixedSobolev.Test n :=
    ⟨fun x => f x * φ x, hf.mul φ.contDiff, φ.hasCompactSupport.mul_left, Set.subset_univ _⟩
  have hψ (x : Point n) : PDE.partialDeriv j ψ.toFun x =
      PDE.partialDeriv j f x * φ x + f x * PDE.partialDeriv j φ.toFun x := by
    change PDE.partialDeriv j (fun y => f y * φ y) x = _
    exact PDE.partialDeriv_mul (hf.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)
  have hw := (hasWeakDerivativeOn_iteratedPartialDeriv hq [j]).integral_identity ψ (Set.subset_univ _)
  have he : (∫ x, q x * PDE.partialDeriv j ψ.toFun x) =
      -(∫ x, PDE.partialDeriv j q x * ψ x) := by
    simp only [domainMeasure, Measure.restrict_univ, PDE.iteratedPartialDeriv,
      List.length_singleton, pow_one, neg_one_mul] at hw
    change (∫ x, q x * PDE.partialDeriv j ψ.toFun x) =
      -(∫ x, PDE.partialDeriv j q x * ψ x) at hw
    exact hw
  have hA : Integrable (fun x => φ x * (PDE.partialDeriv j f x * q x)) :=
    test_mul_integrable φ
      ((PDE.contDiff_top_iteratedPartialDeriv hf [j]).continuous.fun_mul hq.continuous)
  let φj : EAS.MixedSobolev.Test n := SobolevSpace.VectorValued.iteratedPartialDerivTest [j] φ
  have hB : Integrable (fun x => PDE.partialDeriv j φ.toFun x * (f x * q x)) :=
    test_mul_integrable φj (hf.continuous.mul hq.continuous)
  have hexp : (fun x => q x * PDE.partialDeriv j ψ.toFun x) =
      fun x => φ x * (PDE.partialDeriv j f x * q x) +
        PDE.partialDeriv j φ.toFun x * (f x * q x) := by
    funext x
    rw [hψ]
    ring
  have hr : (∫ x, PDE.partialDeriv j q x * ψ x) = ∫ x, φ x * (f x * PDE.partialDeriv j q x) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by change _ * (f x * φ x) = _; ring)
  rw [hexp, integral_add hA hB, hr] at he
  linarith

/-- The classical commutator tested against a compact smooth function is an
identity involving only the bounded field, its gradient, and its L2 top derivative. -/
theorem smooth_transport_test {n : ℕ} (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α : List (Fin n)) (j : Fin n) (φ : EAS.MixedSobolev.Test n) :
    (∫ x, φ x * (PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
      f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x)) =
      (-1 : ℝ) ^ α.length * (∫ x, PDE.iteratedPartialDeriv α φ.toFun x * (f x * PDE.partialDeriv j g x)) +
      (∫ x, φ x * (PDE.partialDeriv j f x * PDE.iteratedPartialDeriv α g x)) +
      ∫ x, PDE.partialDeriv j φ.toFun x * (f x * PDE.iteratedPartialDeriv α g x) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x * PDE.partialDeriv j g x) :=
    hf.mul (PDE.contDiff_top_iteratedPartialDeriv hg [j])
  have hq := PDE.contDiff_top_iteratedPartialDeriv hg α
  have h1 : Integrable (fun x => φ x * PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x) :=
    test_mul_integrable φ (PDE.contDiff_top_iteratedPartialDeriv hF α).continuous
  have h2 : Integrable (fun x => φ x * (f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x)) :=
    test_mul_integrable φ
      (hf.continuous.fun_mul (PDE.contDiff_top_iteratedPartialDeriv hq [j]).continuous)
  have hexp : (fun x => φ x * (PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
      f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x)) =
      fun x => φ x * PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
        φ x * (f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x) := by funext x; ring
  rw [hexp, integral_sub h1 h2, smooth_derivative_test _ hF α φ,
    smooth_transport_first_test f _ hf hq j φ]
  ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.smooth_derivative_test
#print axioms EAS.HomogeneousInterpolation.smooth_transport_first_test
#print axioms EAS.HomogeneousInterpolation.smooth_transport_test
