import EASD.RegularizedDensityRows

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual L2 coordinate curve of a regularized density row. -/
def regularizedDensityBaseCLM {n m : ℕ} (a : JetIndex n m) :
    W^{m+2,2}(ℝ^n) →L[ℝ] DerivLp n 2 Set.univ :=
  (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2) (Ω := Set.univ)).comp
    ((lowerOrderCLM (by norm_num : 1 ≤ 2)).comp (regularizedDensityRowCLM a))

/-- The finite-row temporal theorem applies to the actual derivative rows of
one H(m+2) density curve. Only the differentiated L2 equations and time
regularity remain assumptions; independent row/base compatibility is eliminated. -/
theorem regularized_density_temporal_energy_le {n m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R : ℝ → W^{m+2,2}(ℝ^n))
    (V : W^{m+2,2}(ℝ^n)) (F : JetIndex n m → DerivLp n 2 Set.univ)
    (t ε : ℝ) (hε : 0 ≤ ε) (hR : HasDerivAt R V t)
    (heq : ∀ a : JetIndex n m, regularizedDensityBaseCLM a V =
      -(∑ j : Fin n, (A j).val (baseIndex n 1) •
        (lowerOrderCLM (by norm_num : 1 ≤ 2) (regularizedDensityRowCLM a (R t))).val (singleDerivIndex n j)) +
          ε • wkpLaplacianCLM (regularizedDensityRowCLM a (R t)) + F a) :
    deriv (fun s => ∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R s)‖ ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) *
        (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t)‖ ^ 2) +
          2 * ∑ a : JetIndex n m, ‖F a‖ * ‖regularizedDensityBaseCLM a (R t)‖ := by
  apply density_rows_temporal_energy_le A
    (fun a => regularizedDensityRowCLM a (R t))
    (fun a s => regularizedDensityBaseCLM a (R s))
    (fun a => regularizedDensityBaseCLM a V) F t ε hε
  · intro a
    exact (regularizedDensityBaseCLM a).hasFDerivAt.comp_hasDerivAt t hR
  · intro a
    rfl
  · exact heq

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.regularized_density_temporal_energy_le
