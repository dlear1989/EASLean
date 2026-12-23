import EASD.HomogeneousMollification
import EASD.MollifierBounds

open MeasureTheory SobolevSpace SobolevSpace.Approximation
open scoped ENNReal Topology

namespace EAS.DataApproximation

/-- Regularized bounded homogeneous Sobolev data remain in the same space.
This only assumes local integrability and the top-order weak derivatives of u. -/
theorem mollify_mem_homogeneous {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Mollifier n) (u : EuclideanSpace ℝ (Fin n) → F)
    (hu : LocallyIntegrable u volume) {B : ℝ} (hB : ∀ᵐ x ∂volume, ‖u x‖ ≤ B)
    (htop : ∀ a : Fin k → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → F,
      MemLp g 2 volume ∧
      SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.ofFn a) u g)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (mollifyVector μ ε u) ⊤ volume ∧
    ∀ a : Fin k → Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → F,
      MemLp g 2 volume ∧ SobolevSpace.VectorValued.HasWeakDerivativeOn
        ⊤ (List.ofFn a) (mollifyVector μ ε u) g := by
  constructor
  · exact (mollifyVector_Linfty_bound μ hε hu hB).trans_lt ENNReal.ofReal_lt_top
  · intro a
    obtain ⟨g, hg, hw⟩ := htop a
    refine ⟨mollifyVector μ ε g,
      (MollifyLp.eLpNorm_mollifyVector_le μ hε (by norm_num) hg).trans_lt hg, ?_⟩
    exact SobolevSpace.VectorValued.HasWeakDerivativeOn.mollifyVector μ hε hw

end EAS.DataApproximation

#print axioms EAS.DataApproximation.mollify_mem_homogeneous
