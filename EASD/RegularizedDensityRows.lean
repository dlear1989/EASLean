import EASD.DensityTemporalRows

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual H2 row D^alpha rho extracted from a regularized H(m+2) density. -/
def regularizedDensityRowCLM {n m : ℕ} (a : JetIndex n m) :
    W^{m+2,2}(ℝ^n) →L[ℝ] W^{2,2}(ℝ^n) :=
  SobolevSpace.GraphSpace.derivativeWordCLM (jetWord a)
    (by have := a.1.isLt; simp only [jetWord, List.length_ofFn]; omega)

/-- Every energy row is the SAME derivative coordinate of the original
regularized density and of its Hm restriction. No independent row is assumed. -/
theorem regularizedDensityRow_base {n m : ℕ} (a : JetIndex n m) (R : W^{m+2,2}(ℝ^n)) :
    wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a R)) =
      wordCoordinateCLM m (jetWord a) (lowerOrderCLM (by omega : m ≤ m+2) R) := by
  have ha : (jetWord a).length ≤ m := by
    simpa only [jetWord, List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  let S : W^{m,2}(ℝ^n) := lowerOrderCLM (by omega : m ≤ m+2) R
  have hS := S.property.hasWeakDerivativeOn_list (jetWord a) ha
  have hR := R.property.hasWeakDerivativeOn_list (jetWord a) (ha.trans (by omega : m ≤ m+2))
  have hb : baseRepresentative S = baseRepresentative R := baseRepresentative_lowerOrderCLM _ R
  have he :
      (R.val (derivIndexOfList (jetWord a) (ha.trans (by omega : m ≤ m+2))) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ]
        (S.val (derivIndexOfList (jetWord a) ha) : Point n → ℝ) :=
    hR.unique_ae isOpen_univ (hS.congr_ae (Filter.EventuallyEq.of_eq hb) Filter.EventuallyEq.rfl)
  apply Lp.ext
  change baseRepresentative (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a R)) =ᵐ[domainMeasure n Set.univ] _
  rw [baseRepresentative_lowerOrderCLM, regularizedDensityRowCLM,
    baseRepresentative_derivativeWordCLM, wordCoordinateCLM_of_le _ ha]
  exact he

/-- Actual density rows are differentiable in time whenever the regularized
H(m+2) density curve is; their derivatives are the extracted rows of rho_t. -/
theorem regularizedDensityRow_hasDerivAt {n m : ℕ} (a : JetIndex n m)
    (R : ℝ → W^{m+2,2}(ℝ^n)) (V : W^{m+2,2}(ℝ^n)) (t : ℝ) (hR : HasDerivAt R V t) :
    HasDerivAt (fun s => regularizedDensityRowCLM a (R s)) (regularizedDensityRowCLM a V) t :=
  (regularizedDensityRowCLM a).hasFDerivAt.comp_hasDerivAt t hR

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.regularizedDensityRow_base
#print axioms EAS.HomogeneousEmbedding.regularizedDensityRow_hasDerivAt
