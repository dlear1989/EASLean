import GeneralSplit
import PDE.Spaces.Sobolev.Fractional.Integer.Complex
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n : ℕ}

theorem integer_norm_comparison {k : ℕ} (V : H^{(k : ℝ)}(ℝ^n)) :
    ‖toComplexWkSpace V‖ ≤ 2 * toWkpSpaceNormBound n k * ‖V‖ ∧
    ‖V‖ ≤ ofComplexWkSpaceNormBound n k * ‖toComplexWkSpace V‖ := by
  refine ⟨norm_toComplexWkSpace_le V, ?_⟩
  simpa only [ofComplexWkSpace_toComplexWkSpace] using
    norm_ofComplexWkSpace_le (toComplexWkSpace V)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.integer_norm_comparison
