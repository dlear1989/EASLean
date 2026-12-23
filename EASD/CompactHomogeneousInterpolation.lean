import EASD.OptimizedInterpolation
import PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.Smooth

open MeasureTheory SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation

/-- Homogeneous Gagliardo--Nirenberg powers for compactly supported Ck data.
The constant uses only n,k and the finite derivative family, and never an L²
norm of the function itself. Extending to the full homogeneous graph is a
separate approximation problem. -/
theorem compact_homogeneous_GN {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ k u → HasCompactSupport u →
      ∀ α : List (Fin n), 0 < α.length → α.length < k →
        lpNorm (PDE.iteratedPartialDeriv α u) (derivativeExponent k α.length) volume ≤
          C * (lpNorm u ∞ volume) ^ (1 - (α.length : ℝ) / k) *
            (maxDerivativeLpNorm k k u) ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hrec⟩ := exists_geometric_bound_of_adjacent
    (show 0 ≤ 2 * (k : ℝ) by positivity) k
  refine ⟨C, hC, fun u hu huc α hα hαk => ?_⟩
  have hb := hrec (fun j => maxDerivativeLpNorm k j u)
    (fun j _ => maxDerivativeLpNorm_nonneg k j u)
    (fun j hj hjk => maxDerivativeLpNorm_sq_le hu huc hj hjk) α.length hα hαk
  exact (lpNorm_iteratedPartialDeriv_le_max k u α).trans
    (by simpa only [maxDerivativeLpNorm_zero] using hb)

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.compact_homogeneous_GN
