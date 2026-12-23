import EASD.LowDensityCommutator
import EASD.SmoothTransportTest
import PDE.Spaces.Sobolev.Approximation.Density.Global

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev Filter
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The compact-test expression for the distributional commutator: only the
first and alpha density coordinates occur, so no extra derivative is assumed. -/
def lowDensityTransportTest {n m : ℕ} (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) (φ : Test n) : ℝ :=
  (-1 : ℝ) ^ α.length * testPairingOn 2 (domainMeasure n Set.univ)
      (VectorValued.iteratedPartialDerivTest α φ)
      (wordCoordinateCLM m [] L • wordCoordinateCLM m [j] R) +
    testPairingOn 2 (domainMeasure n Set.univ) φ
      (wordCoordinateCLM m [j] L • wordCoordinateCLM m α R) +
    testPairingOn 2 (domainMeasure n Set.univ) (VectorValued.iteratedPartialDerivTest [j] φ)
      (wordCoordinateCLM m [] L • wordCoordinateCLM m α R)

theorem lowDensityCommutator_continuous {n m : ℕ} (L : W^{m,∞}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) :
    Continuous (fun R : W^{m,2}(ℝ^n) => lowDensityCommutator L R α j) := by
  have ht (q : List (Fin n) × List (Fin n)) :
      Continuous (fun R : W^{m,2}(ℝ^n) => lowDensityTransportTerm L R j q) :=
    wholeSpaceL2Equiv.continuous.comp
      (((ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure n Set.univ) ∞ 2 2
        (wordCoordinateCLM m q.1 L)).continuous.comp (wordCoordinateCLM m (q.2 ++ [j])).continuous)
  have hs (qs : List (List (Fin n) × List (Fin n))) :
      Continuous (fun R : W^{m,2}(ℝ^n) => (qs.map (fun q => lowDensityTransportTerm L R j q)).sum) := by
    induction qs with
    | nil => exact continuous_const
    | cons q qs ih => simpa only [List.map_cons, List.sum_cons] using (ht q).fun_add ih
  exact hs _

theorem lowDensityTransportTest_continuous {n m : ℕ} (L : W^{m,∞}(ℝ^n))
    (α : List (Fin n)) (j : Fin n) (φ : Test n) :
    Continuous (fun R : W^{m,2}(ℝ^n) => lowDensityTransportTest L R α j φ) := by
  have ht (β γ : List (Fin n)) (ψ : Test n) :
      Continuous (fun R : W^{m,2}(ℝ^n) => testPairingOn 2 (domainMeasure n Set.univ) ψ
        (wordCoordinateCLM m β L • wordCoordinateCLM m γ R)) :=
    (testPairingOn 2 (domainMeasure n Set.univ) ψ).continuous.comp
      (((ContinuousLinearMap.mul ℝ ℝ).holderL (domainMeasure n Set.univ) ∞ 2 2
        (wordCoordinateCLM m β L)).continuous.comp (wordCoordinateCLM m γ).continuous)
  exact ((ht [] [j] _).const_mul _).fun_add (ht [j] α φ) |>.fun_add (ht [] α _)

/-- A tested product is unchanged on passing to smooth physical representatives. -/
theorem domain_tested_product_smooth {n m : ℕ}
    (L : W^{m,∞}(ℝ^n)) (R : W^{m,2}(ℝ^n)) (f g : Point n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hL : baseRepresentative L =ᵐ[volume] f) (hR : baseRepresentative R =ᵐ[volume] g)
    (β γ : List (Fin n)) (hβ : β.length ≤ m) (hγ : γ.length ≤ m) (φ : Test n) :
    testPairingOn 2 (domainMeasure n Set.univ) φ
      (wordCoordinateCLM m β L • wordCoordinateCLM m γ R) =
        ∫ x, φ x * (PDE.iteratedPartialDeriv β f x * PDE.iteratedPartialDeriv γ g x) := by
  rw [testPairingOn_apply]
  simp only [domainMeasure, Measure.restrict_univ, smul_eq_mul]
  have hp := Lp.coeFn_lpSMul (r := 2) (wordCoordinateCLM m β L) (wordCoordinateCLM m γ R)
  simp only [domainMeasure, Measure.restrict_univ] at hp
  apply integral_congr_ae
  filter_upwards [hp, wordCoordinate_smooth_ae L f hf hL β hβ,
    wordCoordinate_smooth_ae R g hg hR γ hγ] with x hx hfx hgx
  rw [hx, smul_eq_mul, Pi.mul_apply, hfx, hgx]

/-- The low-frequency remainder represents the distributional commutator for
ALL original Hm densities. Only the fixed coefficient needs a smooth base;
its physical low cutoff supplies that base automatically. -/
theorem lowDensityCommutator_test {n m : ℕ} (hm : 0 < m)
    (L : W^{m,∞}(ℝ^n)) (f : Point n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hL : baseRepresentative L =ᵐ[volume] f) (R : W^{m,2}(ℝ^n))
    (α : List (Fin n)) (hα : α.length ≤ m) (j : Fin n) (φ : Test n) :
    testPairing 2 φ (lowDensityCommutator L R α j) = lowDensityTransportTest L R α j φ := by
  have hs (S : W^{m,2}(ℝ^n)) (g : Point n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
      (hS : baseRepresentative S =ᵐ[volume] g) :
      testPairing 2 φ (lowDensityCommutator L S α j) = lowDensityTransportTest L S α j φ := by
    rw [testPairing_apply]
    have he := lowDensityCommutator_smooth_ae L S f g hf hg hL hS α hα j
    have hi : (∫ x, φ x • lowDensityCommutator L S α j x) =
        ∫ x, φ x * (PDE.iteratedPartialDeriv α (fun y => f y * PDE.partialDeriv j g y) x -
          f x * PDE.partialDeriv j (PDE.iteratedPartialDeriv α g) x) := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [smul_eq_mul, hx]
    rw [hi, smooth_transport_test f g hf hg α j φ]
    unfold lowDensityTransportTest
    rw [domain_tested_product_smooth L S f g hf hg hL hS [] [j] (by simp) (by simp; omega),
      domain_tested_product_smooth L S f g hf hg hL hS [j] α (by simp; omega) hα,
      domain_tested_product_smooth L S f g hf hg hL hS [] α (by simp) hα]
    rfl
  obtain ⟨g, hg, hc, hconv⟩ := globalApproximation_WkpSpace
    (p := (2 : ℝ≥0∞)) (Approximation.standardMollifier n) (by norm_num) m R
  let S (l : ℕ) : W^{m,2}(ℝ^n) := mkWkpSpaceOnOfContDiff (g l) (hg l) (hc l)
  have hS : Tendsto S atTop (𝓝 R) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  have hleft := (((testPairing 2 φ).continuous.comp (lowDensityCommutator_continuous L α j)).tendsto R).comp hS
  have hright := ((lowDensityTransportTest_continuous L α j φ).tendsto R).comp hS
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall (fun l => (hs (S l) (g l) (hg l)
    (by simpa only [S, baseIndex_toList, PDE.iteratedPartialDeriv, baseRepresentative, domainMeasure,
      Measure.restrict_univ] using mkWkpSpaceOnOfContDiff_apply_ae (Ω := Set.univ) (g l) (hg l) (hc l) (baseIndex n m))).symm)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.lowDensityCommutator_continuous
#print axioms EAS.HomogeneousEmbedding.lowDensityTransportTest_continuous
#print axioms EAS.HomogeneousEmbedding.lowDensityCommutator_test
