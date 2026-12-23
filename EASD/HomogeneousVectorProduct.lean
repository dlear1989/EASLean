import EASD.HomogeneousScalarProduct
import EASD.ClosedGraphBilinearLift
import EASD.VectorHomogeneousInclusion
import EASD.DensityFluxW11

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

set_option maxHeartbeats 800000 in
/-- The density times the original Euclidean homogeneous velocity has genuine
Hm weak derivatives. Scalar products are assembled with PDEAtlas components. -/
theorem exists_vector_Hm_product {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k)
    (R : W^{m,2}(ℝ^n)) (U : VelocitySpace n k (Point n)) :
    ∃ Q : W^{m,2}(ℝ^n; Point n),
      (Q.val (baseIndex n m) : Point n → Point n) =ᵐ[volume]
        fun x => baseRepresentative R x • U.val.1 x := by
  have hcomponent (i : Fin n) : ∃ Q : W^{m,2}(ℝ^n), baseRepresentative Q =ᵐ[volume]
      fun x => baseRepresentative R x * U.val.1 x i := by
    let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj i
    obtain ⟨S, hS, _⟩ := exists_velocitySpace (L ∘ U.val.1) (L.comp_memLp U.val.1)
      (fun a => L ∘ U.val.2 a) (fun a => L.comp_memLp (U.val.2 a))
      (fun a => ((mem_graph_iff_weak U.val).mp U.property a).map L)
    obtain ⟨Q, hQ⟩ := exists_scalar_Hm_product hm hmk R S
    refine ⟨Q, ?_⟩
    filter_upwards [hQ, hS] with x hx hy
    exact hx.trans (congrArg (fun z => baseRepresentative R x * z) hy)
  choose Q hQ using hcomponent
  let P : W^{m,2}(ℝ^n; Point n) := SobolevSpace.VectorValued.ofComponentsCLM
    (n := n) (m := n) (k := m) (p := 2) (Ω := ⊤) Q
  refine ⟨P, ?_⟩
  have hbase := SobolevSpace.VectorValued.ofComponentsCLM_coordinate_ae
    (n := n) (m := n) (k := m) (p := 2) (Ω := ⊤) Q (baseIndex n m)
  have hb : (P.val (baseIndex n m) : Point n → Point n) =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun i => (Q i).val (baseIndex n m) x) := by
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hbase
  filter_upwards [hb, ae_all_iff.mpr hQ] with x hx hxi
  rw [hx]
  ext i
  exact hxi i

/-- The zero-order product is already a bounded L² map before proving Hm regularity. -/
def vectorLowerProductCLM {n m k : ℕ} : W^{m,2}(ℝ^n) →L[ℝ]
    VelocitySpace n k (Point n) →L[ℝ] Lp (Point n) 2 (domainMeasure n Set.univ) :=
  ((ContinuousLinearMap.lsmul ℝ ℝ).holderL (domainMeasure n Set.univ) 2 ∞ 2).bilinearComp
    wkpBaseCoordinateCLM vectorHomogeneousBaseCLM

theorem vectorLowerProduct_base_ae {n m k : ℕ} (R : W^{m,2}(ℝ^n))
    (U : VelocitySpace n k (Point n)) :
    (vectorLowerProductCLM R U : Point n → Point n) =ᵐ[domainMeasure n Set.univ]
      fun x => baseRepresentative R x • U.val.1 x := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
    (wkpBaseCoordinateCLM R) (vectorHomogeneousBaseCLM U)
  change ((ContinuousLinearMap.lsmul ℝ ℝ).holder 2
    (wkpBaseCoordinateCLM R) (vectorHomogeneousBaseCLM U) : Point n → Point n) =ᵐ[domainMeasure n Set.univ] _
  filter_upwards [h, vectorHomogeneousBaseCLM_ae U] with x hx hy
  exact hx.trans (congrArg (fun z => baseRepresentative R x • z) hy)

/-- Continuous bilinear Hm product, with existence supplied by the actual
low/high decomposition and boundedness supplied by the closed graph theorem. -/
def vectorHmProductCLM {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    W^{m,2}(ℝ^n) →L[ℝ] VelocitySpace n k (Point n) →L[ℝ] W^{m,2}(ℝ^n; Point n) :=
  closedGraphBilinearLift vectorLowerProductCLM
    (SobolevSpace.VectorValued.coordinateCLM (baseIndex n m))
    SobolevSpace.VectorValued.baseCoordinateCLM_injective (fun R U => by
      obtain ⟨Q, hQ⟩ := exists_vector_Hm_product hm hmk R U
      refine ⟨Q, Lp.ext ?_⟩
      have hQ' : (Q.val (baseIndex n m) : Point n → Point n) =ᵐ[domainMeasure n Set.univ]
          fun x => baseRepresentative R x • U.val.1 x := by
        simpa only [domainMeasure, Measure.restrict_univ] using hQ
      exact hQ'.trans (vectorLowerProduct_base_ae R U).symm)

/-- The continuous Hm product agrees with the original fields almost everywhere. -/
theorem vectorHmProduct_base_ae {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) (R : W^{m,2}(ℝ^n))
    (U : VelocitySpace n k (Point n)) :
    ((vectorHmProductCLM hm hmk R U).val (baseIndex n m) : Point n → Point n) =ᵐ[volume]
      fun x => baseRepresentative R x • U.val.1 x := by
  have h : SobolevSpace.VectorValued.coordinateCLM (baseIndex n m)
      (vectorHmProductCLM hm hmk R U) = vectorLowerProductCLM R U := by
    apply closedGraphBilinearLift_base
  have heq : ((vectorHmProductCLM hm hmk R U).val (baseIndex n m) : Point n → Point n) =ᵐ[domainMeasure n Set.univ]
      (vectorLowerProductCLM R U : Point n → Point n) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Lp (Point n) 2 (domainMeasure n Set.univ) =>
      (f : Point n → Point n)) h)
  simpa only [domainMeasure, Measure.restrict_univ] using heq.trans (vectorLowerProduct_base_ae R U)

/-- Uniform bilinear estimate for density times homogeneous velocity in Hm.
This bound is in the complete graph norms used by the local-existence map. -/
theorem vectorHmProduct_bound {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : W^{m,2}(ℝ^n)) (U : VelocitySpace n k (Point n)),
      ‖vectorHmProductCLM hm hmk R U‖ ≤ C * ‖R‖ * ‖U‖ := by
  let : SeminormedAddCommGroup (VelocitySpace n k (Point n) →L[ℝ] W^{m,2}(ℝ^n; Point n)) := inferInstance
  let : NormedSpace ℝ (VelocitySpace n k (Point n) →L[ℝ] W^{m,2}(ℝ^n; Point n)) := inferInstance
  let P := vectorHmProductCLM hm hmk
  exact ⟨‖P‖, norm_nonneg P, fun R U => P.le_opNorm₂ R U⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_vector_Hm_product
#print axioms EAS.MixedSobolev.vectorHmProductCLM
#print axioms EAS.MixedSobolev.vectorHmProduct_base_ae
#print axioms EAS.MixedSobolev.vectorHmProduct_bound
