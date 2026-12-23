import EASD.HeatMixedKernel
import EASD.HeatDifference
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

abbrev LowerField (n k : ℕ) := VelocitySpace n k (Pt n)

def gainRows (n k : ℕ) (ht : 0 < t) :
    Ambient n k (Pt n) →L[ℝ] Ambient n (k+1) (Pt n) :=
  ((heatCLM n ∞ (Pt n) ht).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun a : Fin (k+1) → Fin n =>
      (heatPartial 2 (Pt n) ht (a 0)).comp ((ContinuousLinearMap.proj (fun j : Fin k => a j.succ)).comp
        (ContinuousLinearMap.snd ℝ _ _)))

theorem gainRows_mem (ht : 0 < t) (U : LowerField n k) :
    gainRows n k ht U.val ∈ graph n (k+1) (Pt n) := by
  apply (mem_graph_iff_weak _).mpr
  intro a
  let b := fun j : Fin k => a j.succ
  have hw := (mem_graph_iff_weak U.val).mp U.property b
  have hf := contDiff_gaussianFlow ht (by exact le_top) (Lp.memLp U.val.1)
  have hg := contDiff_gaussianFlow ht (by norm_num) (Lp.memLp (U.val.2 b))
  have he := smooth_weak_eq hf hg.continuous
    (heat_weak ht (Lp.memLp U.val.1) (Lp.memLp (U.val.2 b)) hw)
  have hd := VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv (Ω := ⊤)
    hf (List.ofFn a)
  have hh : iteratedPartialDeriv (List.ofFn a) (gaussianFlow t U.val.1) =
      partialDeriv (a 0) (gaussianFlow t (U.val.2 b)) := by
    rw [List.ofFn_succ]
    exact congrArg (partialDeriv (a 0)) he
  rw [hh] at hd
  apply hd.congr_ae
  · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
    exact (heat_ae n ∞ (Pt n) ht U.val.1).symm
  · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
    exact (heatPartial_ae 2 (Pt n) ht (a 0) (U.val.2 b)).symm

def gainHeat (n k : ℕ) (ht : 0 < t) :
    LowerField n k →L[ℝ] VField n k :=
  ((gainRows n k ht).comp (graph n k (Pt n)).subtypeL).codRestrict _ (gainRows_mem ht)

theorem gainHeat_base (ht : 0 < t) (U : LowerField n k) :
    ⇑(gainHeat n k ht U).val.1 =ᵐ[volume] gaussianFlow t U.val.1 :=
  heat_ae n ∞ (Pt n) ht U.val.1

end
end EAS.Mild
#print axioms EAS.Mild.gainRows
#print axioms EAS.Mild.gainRows_mem
#print axioms EAS.Mild.gainHeat
#print axioms EAS.Mild.gainHeat_base