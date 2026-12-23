import EASD.HighDensityUniformEstimate
import EASD.LowDensityCutoffEstimate

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A distributional density transport test in the coefficient and gradient
classes; no additional derivative of the density is hidden in the notation. -/
def densityTransportClasses {n m : ℕ}
    (b db : Lp ℝ ∞ (volume : Measure (Point n))) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) (φ : Test n) : ℝ :=
  (-1 : ℝ) ^ α.length * testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest α φ)
      b (sobolevWordVolumeCLM [j] R) +
    testedProductCLM ∞ 2 2 φ db (sobolevWordVolumeCLM α R) +
    testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest [j] φ) b (sobolevWordVolumeCLM α R)

theorem densityTransportClasses_add {n m : ℕ}
    (b c db dc : Lp ℝ ∞ (volume : Measure (Point n))) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    densityTransportClasses (b+c) (db+dc) R α j φ =
      densityTransportClasses b db R α j φ + densityTransportClasses c dc R α j φ := by
  simp only [densityTransportClasses, map_add, add_apply]
  ring

/-- A coefficient graph word, as an actual volume LInfinity class. -/
def coefficientWordVolume {n m : ℕ} (β : List (Fin n)) (L : W^{m,∞}(ℝ^n)) :
    Lp ℝ ∞ (volume : Measure (Point n)) := wholeSpaceRowCLM ∞ (wordCoordinateCLM m β L)

theorem coefficientWordVolume_smooth_ae {n m : ℕ} (L : W^{m,∞}(ℝ^n))
    (f : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hL : baseRepresentative L =ᵐ[volume] f)
    (β : List (Fin n)) (hβ : β.length ≤ m) :
    (coefficientWordVolume β L : Point n → ℝ) =ᵐ[volume] PDE.iteratedPartialDeriv β f :=
  (wholeSpaceRowCLM_ae ∞ _).trans (wordCoordinate_smooth_ae L f hf hL β hβ)

/-- Pulling rows to Lebesgue measure preserves the tested Holder product. -/
theorem domain_tested_product_pullback {n : ℕ} (u : DerivLp n ∞ Set.univ)
    (v : DerivLp n 2 Set.univ) (φ : Test n) :
    testPairingOn 2 (domainMeasure n Set.univ) φ (u • v) =
      testedProductCLM ∞ 2 2 φ (wholeSpaceRowCLM ∞ u) (wholeSpaceRowCLM 2 v) := by
  rw [testPairingOn_apply, testedProductCLM_apply]
  simp only [domainMeasure, Measure.restrict_univ, smul_eq_mul]
  have hp := Lp.coeFn_lpSMul (r := 2) u v
  simp only [domainMeasure, Measure.restrict_univ] at hp
  apply integral_congr_ae
  filter_upwards [hp, wholeSpaceRowCLM_ae ∞ u, wholeSpaceRowCLM_ae 2 v] with x hx hu hv
  rw [hx, smul_eq_mul, Pi.mul_apply, hu, hv]

theorem lowDensityTransportTest_classes {n m : ℕ} (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    lowDensityTransportTest L R α j φ =
      densityTransportClasses (coefficientWordVolume [] L) (coefficientWordVolume [j] L) R α j φ := by
  unfold lowDensityTransportTest
  rw [domain_tested_product_pullback, domain_tested_product_pullback, domain_tested_product_pullback]
  rfl

theorem highDensityTransportTest_classes {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (H R : W^{k+1,2}(ℝ^n)) (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    highDensityTransportTest hk H R α j φ =
      densityTransportClasses (sobolevBoundedBaseCLM (by push_cast; linarith) H)
        (sobolevGradientBaseCLM hk j H) R α j φ := rfl

/-- The canonical bounded Sobolev base and bounded gradient are related by
an actual weak derivative, independently of any smooth representative. -/
theorem sobolevGradientBaseCLM_weak {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (H : W^{k+1,2}(ℝ^n)) (j : Fin n) :
    HasWeakDerivativeOn Set.univ [j] (sobolevBoundedBaseCLM (by push_cast; linarith) H)
      (sobolevGradientBaseCLM hk j H) := by
  have hp : HasWeakDerivativeOn Set.univ [j] (baseRepresentative H)
      (baseRepresentative (partialDerivCLM j H)) := by
    rw [baseRepresentative_partialDerivCLM]
    exact H.property.hasWeakDerivativeOn_first (Nat.succ_pos k) j
  apply hp.congr_ae
  · simpa only [domainMeasure, Measure.restrict_univ] using
      (sobolevBoundedBaseCLM_ae (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) H).symm
  · change baseRepresentative (partialDerivCLM j H) =ᵐ[domainMeasure n Set.univ] sobolevBoundedBaseCLM hk (partialDerivCLM j H)
    simpa only [domainMeasure, Measure.restrict_univ] using (sobolevBoundedBaseCLM_ae hk _).symm

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityTransportClasses_add
#print axioms EAS.HomogeneousEmbedding.lowDensityTransportTest_classes
#print axioms EAS.HomogeneousEmbedding.sobolevGradientBaseCLM_weak
