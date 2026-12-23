import EASD.HomogeneousDerivativeProducts

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace EAS.MixedSobolev
noncomputable section

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Continuous linear maps act on the actual homogeneous velocity graph,
preserving its mixed LInfinity/L2 weak-derivative relations. -/
def mapHomogeneous {n k : ℕ} (L : F →L[ℝ] G) (U : VelocitySpace n k F) :
    VelocitySpace n k G :=
  ⟨(L.compLp U.val.1, fun a => L.compLp (U.val.2 a)), by
    apply (mem_graph_iff_weak _).mpr
    intro a
    apply (((mem_graph_iff_weak U.val).mp U.property a).map L).congr_ae
    · simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
        Function.comp_def] using (L.coeFn_compLp' U.val.1).symm
    · simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
        Function.comp_def] using (L.coeFn_compLp' (U.val.2 a)).symm⟩

/-- The base norm has exactly the bound of the original linear map. -/
theorem mapHomogeneous_base_norm {n k : ℕ} (L : F →L[ℝ] G) (U : VelocitySpace n k F) :
    ‖(mapHomogeneous L U).val.1‖ ≤ ‖L‖ * ‖U.val.1‖ := L.norm_compLp_le U.val.1

/-- Each top derivative has exactly the bound of the original linear map. -/
theorem mapHomogeneous_top_norm {n k : ℕ} (L : F →L[ℝ] G) (U : VelocitySpace n k F)
    (a : Fin k → Fin n) :
    ‖(mapHomogeneous L U).val.2 a‖ ≤ ‖L‖ * ‖U.val.2 a‖ := L.norm_compLp_le (U.val.2 a)

/-- Projection preserves the arbitrary-order weak derivative, with the canonical
Lp representative of the projected base kept explicit. -/
theorem mapHomogeneous_weak {n k : ℕ} (L : F →L[ℝ] G) (U : VelocitySpace n k F)
    (α : List (Fin n)) (d : Point n → F)
    (hd : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α U.val.1 d) :
    SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α (mapHomogeneous L U).val.1 (L ∘ d) := by
  change SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ α (L.compLp U.val.1) (L ∘ d)
  apply (hd.map L).congr_ae
  · simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ,
      Function.comp_def] using (L.coeFn_compLp' U.val.1).symm
  · exact Filter.EventuallyEq.rfl

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.mapHomogeneous
#print axioms EAS.MixedSobolev.mapHomogeneous_base_norm
#print axioms EAS.MixedSobolev.mapHomogeneous_top_norm
#print axioms EAS.MixedSobolev.mapHomogeneous_weak
