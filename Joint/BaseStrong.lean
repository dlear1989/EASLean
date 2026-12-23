import BaseGraph
import EASD.DensityHmTameProduct
open MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open EAS.MixedSobolev
open scoped ENNReal Sobolev Topology
namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 1300000
variable {n k : ℕ} [NeZero n]

theorem integer_graph_path {I : Type*} [TopologicalSpace I] (hk : 1 ≤ k)
    (U : I → VelocitySpace n k ℝ)
    (v : I → Lp ℝ 2 (volume : Measure (Point n))) (hv : Continuous v)
    (he : ∀ s, ⇑(v s) =ᵐ[volume] (U s).val.1)
    (ht : ∀ i, Continuous (fun s => (U s).val.2 (fun _ => i))) :
    ∃ Q : C(I,W^{k,2}(ℝ^n)), ∀ s, baseRepresentative (Q s) =ᵐ[volume] v s := by
  choose Q hQ using fun s => integer_graph_of_base (U s) ((Lp.memLp (v s)).ae_eq (he s))
  let D := fun (a : DerivIndex n k) s => wholeSpaceL2Equiv ((Q s).val a)
  have heq (s) : baseRepresentative (Q s) =ᵐ[volume] v s := (hQ s).trans (he s).symm
  have hb : Continuous (D (baseIndex n k)) := by
    apply hv.congr
    intro s
    exact (Lp.ext ((wholeSpaceL2Equiv_ae _).trans (heq s))).symm
  have hp (i : Fin n) : Continuous (D (topPureDerivIndex n k i)) := by
    apply (ht i).congr
    intro s
    let a : Fin k → Fin n := fun _ => i
    have hw := VectorValued.hasWeakDerivativeOn_real_iff.mp
      ((mem_graph_iff_weak (U s).val).mp (U s).property a)
    have hh : ((U s).val.1 : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] baseRepresentative (Q s) := by
      simpa only [domainMeasure,Measure.restrict_univ] using (hQ s).symm
    have hx : ((Q s).val (derivIndexOfList (List.ofFn a) (by simp)) : Point n → ℝ)
        =ᵐ[volume] (U s).val.2 a := by
      simpa only [domainMeasure,Measure.restrict_univ,TopologicalSpace.Opens.coe_top] using
        ((Q s).property.hasWeakDerivativeOn_list (List.ofFn a) (by simp)).unique_ae isOpen_univ
          (hw.congr_ae hh Filter.EventuallyEq.rfl)
    have hid : derivIndexOfList (List.ofFn a) (by simp) = topPureDerivIndex n k i := by
      simpa only [a,List.ofFn_const,topPureDerivIndex_toList] using
        derivIndexOfList_toList (topPureDerivIndex n k i) (topPureDerivIndex n k i).toList_length_le
    rw [hid] at hx
    exact (Lp.ext ((wholeSpaceL2Equiv_ae _).trans hx)).symm
  refine ⟨⟨Q,continuous_iff_continuousAt.mpr fun s => ?_⟩,heq⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let d := fun a t => ‖D a t - D a s‖
  let N := toWkpSpaceNormBound n k * besselWeightBound n k
  let f := fun t => N * (d (baseIndex n k) t + ∑ i, d (topPureDerivIndex n k i) t)
  have cd (a) (h : Continuous (D a)) : Continuous (d a) :=
    (h.sub (continuous_const (y := D a s))).norm
  have hc : Continuous f := by
    apply continuous_const.mul
    apply (cd _ hb).add
    apply continuous_finsetSum (f:=fun i => d (topPureDerivIndex n k i)) Finset.univ
    intro i _
    exact cd _ (hp i)
  have hz : Tendsto f (𝓝 s) (𝓝 0) := by
    have h := hc.tendsto s
    rwa [show f s = 0 by simp [f,d]] at h
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hz
  have hd (a : DerivIndex n k) : d a t = ‖(Q t - Q s).val a‖ := by
    unfold d D
    rw [← map_sub,wholeSpaceL2Equiv.norm_map]
    rfl
  simpa only [f,N,hd] using norm_le_base_add_sum_top (Q t-Q s) hk
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.integer_graph_path
