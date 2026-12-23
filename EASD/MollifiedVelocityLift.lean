import EASD.MollifiedTop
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

theorem lift_scalar_velocity (r : ℕ) (hr : k ≤ r) (U : VelocitySpace n k ℝ) :
    ∃ V : VelocitySpace n r ℝ, V.val.1 = mollifyBase μ hδ U.val.1 := by
  let f := mollifyVector μ δ U.val.1
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    mollifyVector_contDiff_of_pos μ hδ _ ((Lp.memLp U.val.1).locallyIntegrable le_top)
  have hc (a : Fin r → Fin n) : MemLp (iteratedPartialDeriv (List.ofFn a) f) 2 volume :=
    mollified_top μ hδ U _ (by simpa using hr)
  let W : Ambient n r ℝ := (mollifyBase μ hδ U.val.1, fun a => (hc a).toLp _)
  have hw : W ∈ graph n r ℝ := by
    apply (mem_graph_iff_weak _).mpr
    intro a
    apply (VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv hf (List.ofFn a)).congr_ae
    · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
      exact (mollifyBase_ae μ hδ U.val.1).symm
    · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
      exact (hc a).coeFn_toLp.symm
  exact ⟨⟨W,hw⟩,rfl⟩

theorem mollifyBase_proj (i : Fin n) (U : HeatLp n ∞ (Pt n)) :
    mollifyBase μ hδ ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).compLp U) =
      (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).compLp (mollifyBase μ hδ U) := by
  let L := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
  apply Lp.ext
  apply (mollifyBase_ae μ hδ (L.compLp U)).trans
  have hh : mollifyVector μ δ (L.compLp U) = mollifyVector μ δ (L ∘ U) :=
    convolution_congr (f := scaled μ δ) (ContinuousLinearMap.lsmul ℝ ℝ)
      EventuallyEq.rfl (L.coeFn_compLp' U)
  rw [hh, ← mollifyVector_map μ hδ L ((Lp.memLp U).locallyIntegrable le_top)]
  exact ((L.coeFn_compLp' _).trans ((mollifyBase_ae μ hδ U).fun_comp L)).symm

theorem lift_velocity (r : ℕ) (hr : k ≤ r) (U : VelocitySpace n k (Pt n)) :
    ∃ V : VelocitySpace n r (Pt n), V.val.1 = mollifyBase μ hδ U.val.1 := by
  choose S hS using fun i : Fin n =>
    lift_scalar_velocity μ hδ r hr (mapHomogeneous (EuclideanSpace.proj i) U)
  refine ⟨assembleAxes S, assembleAxes_base _ S ?_⟩
  intro i
  exact (hS i).trans (mollifyBase_proj μ hδ i U.val.1)

end
end EAS.Mild
#print axioms EAS.Mild.lift_scalar_velocity
#print axioms EAS.Mild.mollifyBase_proj
#print axioms EAS.Mild.lift_velocity