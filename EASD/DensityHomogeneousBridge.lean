import EASD.HomogeneousProductOperator
import EASD.DensityFluxHm
import PDE.Spaces.Sobolev.GraphSpace.Operators.WholeSpaceL2

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- A bounded representative of an Hm density carries an actual homogeneous
graph of the same order, retaining the original Hm derivative coordinates. -/
def densityHomogeneousGraph {n m : ℕ} (R : W^{m,2}(ℝ^n))
    (r : Lp ℝ ∞ (volume : Measure (Point n)))
    (hr : baseRepresentative R =ᵐ[volume] r) : EAS.MixedSobolev.VelocitySpace n m ℝ :=
  ⟨(r, fun a => wholeSpaceL2Equiv (R.val (derivIndexOfList (List.ofFn a) (by simp)))), by
    apply (EAS.MixedSobolev.mem_graph_iff_weak _).mpr
    intro a
    apply VectorValued.hasWeakDerivativeOn_real_iff.mpr
    apply (R.property.hasWeakDerivativeOn_list (List.ofFn a) (by simp)).congr_ae
    · simpa only [baseRepresentative, domainMeasure, Measure.restrict_univ] using hr
    · simpa only [domainMeasure, Measure.restrict_univ] using
        (wholeSpaceL2Equiv_ae (R.val (derivIndexOfList (List.ofFn a) (by simp)))).symm⟩

/-- Every top word of the embedded density is controlled by its Hm norm. -/
theorem densityHomogeneousGraph_top_bound {n m : ℕ} (R : W^{m,2}(ℝ^n))
    (r : Lp ℝ ∞ (volume : Measure (Point n))) (hr : baseRepresentative R =ᵐ[volume] r)
    (a : Fin m → Fin n) : ‖(densityHomogeneousGraph R r hr).val.2 a‖ ≤ ‖R‖ := by
  calc
    _ = ‖R.val (derivIndexOfList (List.ofFn a) (by simp))‖ := wholeSpaceL2Equiv.norm_map _
    _ ≤ ‖R.val‖ := PiLp.norm_apply_le _ _
    _ = _ := rfl

/-- The manuscript's Sobolev threshold supplies the bounded density class;
its existence need not be imposed as an extra hypothesis. -/
theorem exists_bounded_density_class {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) :
    ∃ r : Lp ℝ ∞ (volume : Measure (Point n)), baseRepresentative R =ᵐ[volume] r := by
  obtain ⟨B, hb⟩ := SobolevSpace.Product.exists_ae_bound_of_dimension_lt hm (toRepresentative R)
  have hmeas : AEStronglyMeasurable (baseRepresentative R) volume := by
    change AEStronglyMeasurable (R.val (baseIndex n m) : Point n → ℝ) volume
    simpa only [domainMeasure, Measure.restrict_univ] using (Lp.aestronglyMeasurable (R.val (baseIndex n m)))
  have hmem : MemLp (baseRepresentative R) ∞ volume := memLp_top_of_bound hmeas B hb
  exact ⟨hmem.toLp (baseRepresentative R), hmem.coeFn_toLp.symm⟩

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.densityHomogeneousGraph
#print axioms EAS.HomogeneousInterpolation.densityHomogeneousGraph_top_bound
#print axioms EAS.HomogeneousInterpolation.exists_bounded_density_class
