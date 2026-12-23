import EASD.RegularizedDensityRows
import PDE.Spaces.Sobolev.GraphSpace.Operators.Laplacian.HigherOrder

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual diffusion graph of the regularized density retains all Hm
coordinates. No separate diffusion field or derivative compatibility is assumed. -/
def regularizedDensityLaplacianCLM {n m : ℕ} : W^{m+2,2}(ℝ^n) →L[ℝ] W^{m,2}(ℝ^n) :=
  higherOrderLaplacianCLM le_rfl

/-- Differentiating the Hm diffusion graph gives EXACTLY the L2 Laplacian
of the actual H2 row extracted from the same density. -/
theorem regularizedDensityRow_laplacian {n m : ℕ} (a : JetIndex n m)
    (R : W^{m+2,2}(ℝ^n)) :
    wordCoordinateCLM m (jetWord a) (regularizedDensityLaplacianCLM R) =
      wkpLaplacianCLM (regularizedDensityRowCLM a R) := by
  have ha : (jetWord a).length ≤ m := by
    simpa only [jetWord, List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  have hc := derivativeWordCLM_higherOrderLaplacianCLM (s := 0) (r := m)
    (jetWord a) (by omega) (le_rfl : m+2 ≤ m+2) R
  have he := congrArg (fun U : W^{0,2}(ℝ^n) => wkpBaseCoordinateCLM U) hc
  rw [higherOrderLaplacianCLM_base, lowerOrderCLM_derivativeWordCLM_apply] at he
  simpa only [wordCoordinateCLM_of_le (jetWord a) ha, wkpBaseCoordinateCLM,
    wkpCoordinateCLM_apply, derivativeWordCLM_apply, derivativeWordIndex_baseIndex,
    regularizedDensityLaplacianCLM, regularizedDensityRowCLM, laplacian_eq_wkpLaplacianCLM] using he

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.regularizedDensityRow_laplacian
