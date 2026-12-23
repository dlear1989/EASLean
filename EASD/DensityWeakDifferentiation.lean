import EASD.DensityRowSources

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Weak differentiation of an actual Sobolev coordinate, tested against an
arbitrary compact smooth function. No classical representative is required. -/
theorem sobolev_word_test_identity {n m : ℕ} (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (hα : α.length ≤ m) (φ : Test n) :
    testPairing 2 (VectorValued.iteratedPartialDerivTest α φ) (sobolevWordVolumeCLM [] R) =
      (-1 : ℝ) ^ α.length * testPairing 2 φ (sobolevWordVolumeCLM α R) := by
  have hw := (R.property.hasWeakDerivativeOn_list α hα).integral_identity φ (Set.subset_univ _)
  simp only [domainMeasure, Measure.restrict_univ] at hw
  have hbase : (sobolevWordVolumeCLM [] R : Point n → ℝ) =ᵐ[volume] baseRepresentative R := by
    have hb := wholeSpaceRowCLM_ae 2 (wordCoordinateCLM m [] R)
    simpa only [sobolevWordVolumeCLM, ContinuousLinearMap.comp_apply, wordCoordinateCLM_of_le [] (by simp), wkpCoordinateCLM_apply,
      derivIndexOfList_nil, baseRepresentative] using hb
  have htop : (sobolevWordVolumeCLM α R : Point n → ℝ) =ᵐ[volume]
      (R.val (derivIndexOfList α hα) : Point n → ℝ) := by
    simpa only [sobolevWordVolumeCLM, ContinuousLinearMap.comp_apply, wordCoordinateCLM_of_le α hα, wkpCoordinateCLM_apply] using
      wholeSpaceRowCLM_ae 2 (wordCoordinateCLM m α R)
  rw [testPairing_apply, testPairing_apply]
  have hb : (∫ x, (VectorValued.iteratedPartialDerivTest α φ) x • sobolevWordVolumeCLM [] R x) =
      ∫ x, baseRepresentative R x * PDE.iteratedPartialDeriv α φ.toFun x := by
    apply integral_congr_ae
    filter_upwards [hbase] with x hx
    change PDE.iteratedPartialDeriv α φ.toFun x * sobolevWordVolumeCLM [] R x = _
    rw [hx, mul_comm]
  have ht : (∫ x, φ x • sobolevWordVolumeCLM α R x) =
      ∫ x, (R.val (derivIndexOfList α hα) : Point n → ℝ) x * φ x := by
    apply integral_congr_ae
    filter_upwards [htop] with x hx
    simp only [smul_eq_mul, hx, mul_comm]
  rw [hb, ht]
  exact hw

/-- Testing the ZERO-ORDER PDE on D^alpha phi yields the differentiated L2
equation after the derivative, diffusion and transport identifications.
The zero-order equation is the only PDE identity assumed here. -/
theorem density_differentiated_equation_from_pde {n m : ℕ}
    (V D Q : W^{m,2}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (b db : Fin n → Lp ℝ ∞ (volume : Measure (Point n)))
    (α : List (Fin n)) (hα : α.length ≤ m) (ε : ℝ)
    (W T : Lp ℝ 2 (volume : Measure (Point n)))
    (hpde : ∀ ψ : Test n, testPairing 2 ψ (sobolevWordVolumeCLM [] V) =
      -(∑ j : Fin n, testedProductCLM ∞ 2 2 ψ (b j) (sobolevWordVolumeCLM [j] R)) +
        ε * testPairing 2 ψ (sobolevWordVolumeCLM [] D) - testPairing 2 ψ (sobolevWordVolumeCLM [] Q))
    (hcomm : ∀ φ : Test n, testPairing 2 φ W = ∑ j : Fin n, densityTransportClasses (b j) (db j) R α j φ)
    (htransport : ∀ φ : Test n, testPairing 2 φ T =
      -(∑ j : Fin n, testedProductCLM ∞ 2 2 φ (db j) (sobolevWordVolumeCLM α R)) -
      ∑ j : Fin n, testedProductCLM ∞ 2 2 (VectorValued.iteratedPartialDerivTest [j] φ) (b j) (sobolevWordVolumeCLM α R)) :
    sobolevWordVolumeCLM α V = -T + ε • sobolevWordVolumeCLM α D - W - sobolevWordVolumeCLM α Q := by
  apply density_L2_eq_of_test
  intro φ
  have hp := hpde (VectorValued.iteratedPartialDerivTest α φ)
  rw [sobolev_word_test_identity V α hα φ, sobolev_word_test_identity D α hα φ,
    sobolev_word_test_identity Q α hα φ] at hp
  have hc := hcomm φ
  simp only [densityTransportClasses, Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  have ht := htransport φ
  have hs : (-1 : ℝ) ^ α.length * (-1 : ℝ) ^ α.length = 1 := by rw [← mul_pow]; simp
  rw [map_sub, map_sub, map_add, map_neg, map_smul]
  simp only [smul_eq_mul]
  generalize hsign : (-1 : ℝ) ^ α.length = s at hp hc hs
  have hs2 : s ^ 2 = 1 := by nlinarith only [hs]
  have hp2 := congrArg (fun z : ℝ => s * z) hp
  ring_nf at hp2
  rw [hs2] at hp2
  nlinarith only [hp2, hc, ht]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.sobolev_word_test_identity
#print axioms EAS.HomogeneousEmbedding.density_differentiated_equation_from_pde
