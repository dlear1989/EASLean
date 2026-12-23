import EASD.MollifiedVelocityLift
import PDE.Spaces.Sobolev.Approximation.Convolution.HigherOrder
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}


open scoped Convolution
variable (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)

include hδ in
theorem lift_Hm (r : ℕ) {f : Pt n → ℝ} (hf : MemLp f 2 volume) :
    ∃ V : W^{r,2}(ℝ^n; ℝ), ⇑(V.val (baseIndex n r)) =ᵐ[volume] mollifyVector μ δ f := by
  let g := mollifyVector μ δ f
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    mollifyVector_contDiff_of_pos μ hδ _ (hf.locallyIntegrable (by norm_num))
  let D := fun a : DerivIndex n r => iteratedPartialDeriv a.toList g
  have hd (a : DerivIndex n r) : MemLp (D a) 2 (domainMeasure n Set.univ) := by
    simp only [domainMeasure,Measure.restrict_univ]
    exact mollified_L2_derivatives μ hδ hf _
  have hw (a : DerivIndex n r) : VectorValued.HasWeakDerivativeOn ⊤ a.toList
      (D (baseIndex n r)) (D a) := by
    simp only [D,baseIndex_toList,iteratedPartialDeriv]
    exact VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv hg _
  refine ⟨VectorValued.ofWeakDerivatives D hd hw,?_⟩
  have he := VectorValued.ofWeakDerivatives_apply_ae (Ω := ⊤) (p := 2) D hd hw (baseIndex n r)
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  apply he.trans
  simp only [D,baseIndex_toList,iteratedPartialDeriv,g,EventuallyEq.rfl]

theorem lift_density (r : ℕ) (R : DensitySpace n k) :
    ∃ V : DensitySpace n r, V.val.2 = (mollifyDensity μ hδ R).val.2 := by
  let f := R.val.1.val (baseIndex n k)
  have hf : MemLp f 2 volume := by simpa [domainMeasure] using Lp.memLp f
  obtain ⟨H,hH⟩ := lift_Hm μ hδ r hf
  let W := mollifyDensity μ hδ R
  have he : ⇑(W.val.1.val (baseIndex n k)) =ᵐ[volume] mollifyVector μ δ f :=
    VectorValued.mollify_apply_ae μ hδ (by norm_num) R.val.1 (baseIndex n k)
  have hc := (mem_densityGraph_iff_ae W.val).mp W.property
  have hm : (H,W.val.2) ∈ densityGraph n r := by
    apply (mem_densityGraph_iff_ae _).mpr
    simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hc ⊢
    exact (hH.trans he.symm).trans hc
  exact ⟨⟨_,hm⟩,rfl⟩

theorem lift_state (r : ℕ) (hr : k ≤ r) (Z : StateSpace n k) :
    ∃ W : StateSpace n r, W.1.val.2 = (mollifyState μ hδ Z).1.val.2 ∧
      W.2.val.1 = (mollifyState μ hδ Z).2.val.1 := by
  obtain ⟨R,hR⟩ := lift_density μ hδ r Z.1
  obtain ⟨U,hU⟩ := lift_velocity μ hδ (r+1) (Nat.succ_le_succ hr) Z.2
  exact ⟨(R,U),hR,hU⟩

end
end EAS.Mild
#print axioms EAS.Mild.lift_Hm
#print axioms EAS.Mild.lift_density
#print axioms EAS.Mild.lift_state