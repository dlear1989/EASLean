import EASD.VelocityWeakAdvection
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

def baseTestU (U : VField n k) (l : Fin n) (φ : Test n) :=
  testPairing ∞ φ (mapHomogeneous (EuclideanSpace.proj l) U).val.1

def lapTestU (U : VField n k) (l : Fin n) (φ : Test n) :=
  ∑ i : Fin n, baseTestU U l (iteratedPartialDerivTest [i,i] φ)

/-- Order-zero velocity equation against scalar tests, component by component. -/
def ViscousVelocityPDE (U : ℝ → VField n k) (F : VField n k) (t ε : ℝ) : Prop :=
  ∀ l (ψ : Test n), HasDerivAt (fun s => baseTestU (U s) l ψ)
    (-advTest hk (U t) l ψ + ε * lapTestU (U t) l ψ + baseTestU F l ψ) t

omit [NeZero n] in
theorem lapTestU_word (U : VField n k) (W : W^{2,2}(ℝ^n)) (p : VelocityIndex n k)
    (hb : velocityRow p.2 (U.val.2 p.1) =
      wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)) (φ : Test n) :
    lapTestU U p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ) =
      (-1:ℝ)^(k+1) * testPairing 2 φ (wholeSpaceL2Equiv (wkpLaplacianCLM W)) := by
  rw [lapTestU, velocity_laplace_test, ← hb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := List.ofFn p.1
  have he : iteratedPartialDerivTest [i,i] (iteratedPartialDerivTest a φ) =
      iteratedPartialDerivTest a (iteratedPartialDerivTest [i,i] φ) := by
    change iteratedPartialDerivTest [i] (iteratedPartialDerivTest [i] (iteratedPartialDerivTest a φ)) = _
    rw [test_word_commute a i φ, test_word_commute a i]
    rfl
  rw [he]
  exact velocity_test_word U p _

omit [NeZero n] in
theorem timeTestU_word (U : ℝ → VField n k) (p : VelocityIndex n k)
    (v : DerivLp n 2 Set.univ) (t : ℝ) (hv : HasDerivAt (velocitySlice U p) v t)
    (φ : Test n) :
    HasDerivAt (fun s => baseTestU (U s) p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ))
      ((-1:ℝ)^(k+1) * testPairing 2 φ (wholeSpaceL2Equiv v)) t := by
  let L : DerivLp n 2 Set.univ →L[ℝ] ℝ :=
    (testPairing 2 φ).comp wholeSpaceL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun s => baseTestU (U s) p.2 (iteratedPartialDerivTest (List.ofFn p.1) φ)) =
      fun s => (-1:ℝ)^(k+1) * L (velocitySlice U p s) :=
    funext fun s => velocity_test_word (U s) p φ
  rw [he]
  exact (L.hasFDerivAt.comp_hasDerivAt t hv).const_mul _

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.lapTestU_word
#print axioms EAS.HomogeneousEmbedding.timeTestU_word
