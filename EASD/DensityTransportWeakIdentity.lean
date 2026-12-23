import EASD.DensityTransportClasses
import EASD.DensityTransportEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The L2 inner product against the class of a real test is the weak pairing. -/
theorem domain_inner_test {n : ℕ} (u v : DerivLp n 2 Set.univ) (φ : Test n)
    (hv : (v : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] φ) :
    ⟪u,v⟫_ℝ = testPairingOn 2 (domainMeasure n Set.univ) φ u := by
  rw [L2.inner_def, testPairingOn_apply]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]
  simp only [Real.inner_apply]
  ring

/-- Multiplication by a real LInfinity coefficient is symmetric on real L2. -/
theorem domain_multiplier_inner_swap {n : ℕ} (c : DerivLp n ∞ Set.univ)
    (u v : DerivLp n 2 Set.univ) : ⟪c • u,v⟫_ℝ = ⟪c • v,u⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r := 2) c u, Lp.coeFn_lpSMul (r := 2) c v] with x hx hy
  rw [hx, hy]
  simp only [smul_eq_mul, Pi.mul_apply, Real.inner_apply]
  ring

/-- The tested transport identity needed in the differentiated density PDE
holds for the ACTUAL H1 row and W1Infinity coefficient, without smoothness
of either. PDEAtlas supplies whole-space weak integration by parts. -/
theorem density_transport_weak_identity {n : ℕ} (A : W^{1,∞}(ℝ^n))
    (Z : W^{1,2}(ℝ^n)) (j : Fin n) (φ : Test n) :
    testPairingOn 2 (domainMeasure n Set.univ) φ
      (A.val (baseIndex n 1) • Z.val (singleDerivIndex n j)) =
        -testPairingOn 2 (domainMeasure n Set.univ) φ
          (A.val (singleDerivIndex n j) • Z.val (baseIndex n 1)) -
        testPairingOn 2 (domainMeasure n Set.univ) (VectorValued.iteratedPartialDerivTest [j] φ)
          (A.val (baseIndex n 1) • Z.val (baseIndex n 1)) := by
  let P : W^{1,2}(ℝ^n) := mkWkpSpaceOnOfContDiff φ.toFun φ.contDiff φ.hasCompactSupport
  have hb : (P.val (baseIndex n 1) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] φ := by
    simpa only [P, baseIndex_toList, PDE.iteratedPartialDeriv, TestFunction.toFun_eq_coe] using
      mkWkpSpaceOnOfContDiff_apply_ae (Ω := Set.univ) φ.toFun φ.contDiff φ.hasCompactSupport (baseIndex n 1)
  have hd : (P.val (singleDerivIndex n j) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ]
      (VectorValued.iteratedPartialDerivTest [j] φ) := by
    change (P.val (singleDerivIndex n j) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] (fun x => PDE.iteratedPartialDeriv [j] φ.toFun x)
    simpa only [P, singleDerivIndex_toList] using
      mkWkpSpaceOnOfContDiff_apply_ae (Ω := Set.univ) φ.toFun φ.contDiff φ.hasCompactSupport (singleDerivIndex n j)
  have he := inner_mul_deriv_add_inner_mul_deriv_univ A j Z P
  rw [domain_inner_test _ _ φ hb, domain_multiplier_inner_swap,
    domain_inner_test _ _ (VectorValued.iteratedPartialDerivTest [j] φ) hd,
    domain_inner_test _ _ φ hb] at he
  linarith only [he]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.domain_inner_test
#print axioms EAS.HomogeneousEmbedding.domain_multiplier_inner_swap
#print axioms EAS.HomogeneousEmbedding.density_transport_weak_identity
