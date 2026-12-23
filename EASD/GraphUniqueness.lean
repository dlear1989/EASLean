import EASD.StateSpace

open MeasureTheory SobolevSpace.VectorValued TopologicalSpace Set Filter
open scoped ENNReal

namespace EAS.MixedSobolev
noncomputable section

/-- The base L∞ class determines every top-order derivative coordinate uniquely. -/
theorem velocity_base_injective {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    Function.Injective (fun U : VelocitySpace n k F => U.val.1) := by
  intro U V hbase
  apply Subtype.ext
  apply Prod.ext hbase
  funext a
  apply Lp.ext
  have hU := (mem_graph_iff_weak U.val).mp U.property a
  have hV := (mem_graph_iff_weak V.val).mp V.property a
  have hfun : (U.val.1 : Point n → F) = (V.val.1 : Point n → F) :=
    congrArg (fun f : Lp F ⊤ (volume : Measure (Point n)) => (f : Point n → F)) hbase
  rw [← hfun] at hV
  simpa only [SobolevSpace.domainMeasure, Opens.coe_top, Measure.restrict_univ]
    using hU.ae_eq hV

/-- Compatibility and weak-derivative uniqueness leave no independent density copies. -/
theorem density_base_injective {n m : ℕ} :
    Function.Injective (fun U : DensitySpace n m => densityBase 2 U.val.1) := by
  intro U V hbase
  have hH : U.val.1 = V.val.1 := by
    apply SobolevSpace.VectorValued.baseCoordinateCLM_injective
    exact hbase
  have hU := (mem_densityGraph_iff_ae U.val).mp U.property
  have hV := (mem_densityGraph_iff_ae V.val).mp V.property
  have hfun : (densityBase 2 U.val.1 : Point n → ℝ) =
      (densityBase 2 V.val.1 : Point n → ℝ) :=
    congrArg (fun f : Lp ℝ 2 (SobolevSpace.domainMeasure n (⊤ : Opens (Point n))) =>
      (f : Point n → ℝ)) hbase
  have hW : U.val.2 = V.val.2 := by
    apply SobolevSpace.VectorValued.baseCoordinateCLM_injective
    apply Lp.ext
    exact hU.symm.trans ((EventuallyEq.of_eq hfun).trans hV)
  exact Subtype.ext (Prod.ext hH hW)

/-- The complete state is determined by the actual density and velocity classes. -/
theorem state_base_injective {n m : ℕ} :
    Function.Injective (fun U : StateSpace n m => (densityBase 2 U.1.val.1, U.2.val.1)) := by
  intro U V h
  exact Prod.ext (density_base_injective (congrArg Prod.fst h))
    (velocity_base_injective (congrArg Prod.snd h))

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.velocity_base_injective
#print axioms EAS.MixedSobolev.density_base_injective
#print axioms EAS.MixedSobolev.state_base_injective
