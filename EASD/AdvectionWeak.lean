import EASD.AdvectionRows
import EASD.NearRepresentatives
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

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

theorem advScalar_base (i : Fin n) (U V : ScalarFlow n k)
    {g : Pt n → ℝ} (hg : ContDiff ℝ 1 g) (hV : ⇑V.val.1 =ᵐ[volume] g) :
    ⇑(advScalarRows hk i U V).1 =ᵐ[volume] fun x => U.val.1 x * partialDeriv i g x := by
  apply ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) U.val.1
    (homogeneousGradientBaseCLM hk i V)).trans
  filter_upwards [near_axis_ae hk V hg hV i] with x hx
  exact congrArg (fun r : ℝ => U.val.1 x * r) hx

theorem advScalar_smooth (i : Fin n) (U V : ScalarFlow n k) (f g : Pt n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : ⇑U.val.1 =ᵐ[volume] f) (hV : ⇑V.val.1 =ᵐ[volume] g) :
    advScalarRows hk i U V ∈ graph n k ℝ := by
  have hb : ⇑(advScalarRows hk i U V).1 =ᵐ[volume] fun x => f x * partialDeriv i g x := by
    filter_upwards [advScalar_base hk i U V (hg.of_le (by simp)) hV,hU] with x hx hy
    rw [hx,hy]
  apply (mem_graph_iff_weak _).mpr
  intro a
  apply (VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv
    (hf.mul (contDiff_top_iteratedPartialDeriv hg [i])) (List.ofFn a)).congr_ae
  · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
    exact hb.symm
  · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
    exact (advScalar_top hk i U V f g hf hg hU hV a).symm

theorem advScalar_mem (i : Fin n) (U V : ScalarFlow n k) :
    advScalarRows hk i U V ∈ graph n k ℝ := by
  let μ : Mollifier n := standardMollifier n
  have hK : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have ht := ((advScalar_continuous hk i).tendsto (U,V)).comp
    ((scalar_homogeneous_mollification_tendsto hK μ U).prodMk_nhds
      (scalar_homogeneous_mollification_tendsto hK μ V))
  apply (graph_closed (F := ℝ) n k).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h : 0 < ε := hε
  change advScalarRows hk i (mollifyVelocityReal μ ε U) (mollifyVelocityReal μ ε V) ∈ graph n k ℝ
  simp only [mollifyVelocityReal, dite_eq_left h]
  exact advScalar_smooth hk i _ _ (mollifyVector μ ε U.val.1) (mollifyVector μ ε V.val.1)
    (mollifyVector_contDiff_of_pos μ h U.val.1 ((Lp.memLp U.val.1).locallyIntegrable le_top))
    (mollifyVector_contDiff_of_pos μ h V.val.1 ((Lp.memLp V.val.1).locallyIntegrable le_top))
    (mollifyBase_ae μ h U.val.1) (mollifyBase_ae μ h V.val.1)

end
end EAS.Mild
#print axioms EAS.Mild.advScalar_base
#print axioms EAS.Mild.advScalar_smooth
#print axioms EAS.Mild.advScalar_mem