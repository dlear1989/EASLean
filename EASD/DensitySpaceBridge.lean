import EASD.DensitySpace
import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Scalar
import PDE.Spaces.Sobolev.GraphSpace.Representatives.Bridge

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace TopologicalSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The concrete density assumptions used earlier define an element of the complete
compatible intersection, with the original density represented in both components. -/
theorem exists_densitySpace {n m : ℕ}
    (ρH : GlobalSobolevSpace n m 2) (ρW : GlobalSobolevSpace n 1 1)
    (heq : ρW.toFun = ρH.toFun) :
    ∃ U : DensitySpace n m,
      (densityBase 2 U.val.1 : Point n → ℝ) =ᵐ[volume] ρH.toFun ∧
      (densityBase 1 U.val.2 : Point n → ℝ) =ᵐ[volume] ρH.toFun := by
  let H : W^{m,2}(ℝ^n; ℝ) := SobolevSpace.VectorValued.scalarEquiv.symm (ofRepresentative ρH)
  let W : W^{1,1}(ℝ^n; ℝ) := SobolevSpace.VectorValued.scalarEquiv.symm (ofRepresentative ρW)
  have hH : (densityBase 2 H : Point n → ℝ) =ᵐ[volume] ρH.toFun := by
    change ((ofRepresentative ρH).val (baseIndex n m) : Point n → ℝ) =ᵐ[volume] _
    simpa only [domainMeasure, Measure.restrict_univ] using ofRepresentative_base_ae ρH
  have hW : (densityBase 1 W : Point n → ℝ) =ᵐ[volume] ρH.toFun := by
    change ((ofRepresentative ρW).val (baseIndex n 1) : Point n → ℝ) =ᵐ[volume] _
    simpa only [domainMeasure, Measure.restrict_univ, heq] using ofRepresentative_base_ae ρW
  have hmem : (H, W) ∈ densityGraph n m := by
    apply (mem_densityGraph_iff_ae _).mpr
    simpa only [domainMeasure, Opens.coe_top, Measure.restrict_univ] using hH.trans hW.symm
  exact ⟨⟨(H, W), hmem⟩, hH, hW⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_densitySpace
