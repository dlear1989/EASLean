import EASD.VelocityOrderZero
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

omit [NeZero n] in
theorem velocityRow_sub (i : Fin n) (u v : VectorL2 n) :
    wholeSpaceL2Equiv (velocityRow i (u-v)) =
    wholeSpaceL2Equiv (velocityRow i u) - (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).compLp v := by
  simp only [velocityRow, LinearIsometryEquiv.apply_symm_apply]
  let P := (EuclideanSpace.proj i : Point n →L[ℝ] ℝ)
  apply Lp.ext
  filter_upwards [P.coeFn_compLp (u-v), P.coeFn_compLp u, P.coeFn_compLp v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (P.compLp u) (P.compLp v)] with x hx hy hz hu hv
  rw [hx,hv,Pi.sub_apply,hy,hz,hu,Pi.sub_apply,map_sub]

set_option maxHeartbeats 850000 in
theorem velocity_equation_from_pde (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ)
    (hpde : ViscousVelocityPDE hk U F t ε) (p : VelocityIndex n k)
    (W : W^{2,2}(ℝ^n)) (v : DerivLp n 2 Set.univ)
    (hv : HasDerivAt (velocitySlice U p) v t)
    (hb : velocitySlice U p t = wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)) :
    v = -advRow hk (U t) W + ε • wkpLaplacianCLM W + velocityRowSource hk0 hk (U t) F p := by
  apply wholeSpaceL2Equiv.injective
  apply density_L2_eq_of_test
  intro φ
  have he := (timeTestU_word U p v t hv φ).unique
    (hpde p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ))
  have hf : baseTestU F p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ) =
      (-1:ℝ)^(k+1) * testPairing 2 φ (wholeSpaceL2Equiv (velocityRow p.2 (F.val.2 p.1))) :=
    velocity_test_word F p φ
  rw [lapTestU_word (U t) W p hb φ, hf] at he
  have ht := advRow_test hk0 hk (U t) W p hb φ
  simp only [map_add, map_neg, map_smul, velocityRowSource, velocityRow_sub, map_sub, smul_eq_mul]
  generalize hs : (-1:ℝ)^(k+1) = s at he ht
  have hs2 : s^2 = 1 := by rw [← hs, ← pow_mul, mul_comm, pow_mul]; norm_num
  have alg (x y d f b c : ℝ) (e : s*x = -y + ε*(s*d) + s*f) (g : s*y = b+c) :
      x = -b + ε*d + (f-c) := by
    have hh := congrArg (fun r : ℝ => s*r) e
    ring_nf at hh
    rw [hs2] at hh
    nlinarith only [hh,g]
  exact alg _ _ _ _ _ _ he ht

include hk0 in
theorem velocity_rows_from_pde (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ)
    (hpde : ViscousVelocityPDE hk U F t ε)
    (hreg : ∀ p, DifferentiableAt ℝ (velocitySlice U p) t ∧
      ∃ W : W^{2,2}(ℝ^n), velocitySlice U p t =
        wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)) :
    ViscousVelocityRows hk0 hk U F t ε := by
  choose W hb using fun p => (hreg p).2
  exact ⟨W,fun p => deriv (velocitySlice U p) t,fun p => (hreg p).1.hasDerivAt,hb,
    fun p => velocity_equation_from_pde hk0 hk U F t ε hpde p (W p) _ (hreg p).1.hasDerivAt (hb p)⟩

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocityRow_sub
#print axioms EAS.HomogeneousEmbedding.velocity_equation_from_pde
#print axioms EAS.HomogeneousEmbedding.velocity_rows_from_pde
