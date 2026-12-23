import EASD.HomogeneousSobolevInclusion
import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Components
import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Topology

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

set_option maxHeartbeats 800000 in
/-- The complete homogeneous vector datum belongs to W^{r,∞}, with its actual
base class retained. Scalar inclusions are assembled using PDEAtlas's component map. -/
theorem exists_vector_homogeneous_sobolev {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) (U : VelocitySpace n k (Point n)) :
    ∃ V : W^{r,∞}(ℝ^n; Point n),
      (V.val (baseIndex n r) : Point n → Point n) =ᵐ[volume] U.val.1 := by
  have hcomponent (i : Fin n) : ∃ V : W^{r,∞}(ℝ^n),
      (V.val (baseIndex n r) : Point n → ℝ) =ᵐ[volume] fun x => U.val.1 x i := by
    let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj i
    obtain ⟨S, hS, _⟩ := exists_velocitySpace (L ∘ U.val.1) (L.comp_memLp U.val.1)
      (fun a => L ∘ U.val.2 a) (fun a => L.comp_memLp (U.val.2 a))
      (fun a => ((mem_graph_iff_weak U.val).mp U.property a).map L)
    obtain ⟨V, hV⟩ := exists_homogeneous_sobolev hk S
    exact ⟨V, hV.trans hS⟩
  choose Q hQ using hcomponent
  refine ⟨SobolevSpace.VectorValued.ofComponentsCLM
    (n := n) (m := n) (k := r) (p := ∞) (Ω := ⊤) Q, ?_⟩
  have hbase := SobolevSpace.VectorValued.ofComponentsCLM_coordinate_ae
    (n := n) (m := n) (k := r) (p := ∞) (Ω := ⊤) Q (baseIndex n r)
  have hbase' : ((SobolevSpace.VectorValued.ofComponentsCLM
    (n := n) (m := n) (k := r) (p := ∞) (Ω := ⊤) Q).val (baseIndex n r) :
      Point n → Point n) =ᵐ[volume]
      fun x => WithLp.toLp 2 (fun i => (Q i).val (baseIndex n r) x) := by
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hbase
  filter_upwards [hbase', ae_all_iff.mpr hQ] with x hx hxi
  rw [hx]
  ext i
  exact hxi i

/-- Vector base coordinate pulled back along the measure-preserving identity. -/
def vectorHomogeneousBaseCLM {n k : ℕ} :
    VelocitySpace n k (Point n) →L[ℝ] Lp (Point n) ∞ (domainMeasure n Set.univ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (wholeSpaceIdPreserving n)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (Lp (Point n) ∞ (volume : Measure (Point n)))
      ((Fin k → Fin n) → Lp (Point n) 2 (volume : Measure (Point n)))).comp
        (graph n k (Point n)).subtypeL)

theorem vectorHomogeneousBaseCLM_ae {n k : ℕ} (U : VelocitySpace n k (Point n)) :
    (vectorHomogeneousBaseCLM U : Point n → Point n) =ᵐ[domainMeasure n Set.univ] U.val.1 := by
  change (Lp.compMeasurePreserving id (wholeSpaceIdPreserving n) U.val.1 : Point n → Point n)
    =ᵐ[domainMeasure n Set.univ] (U.val.1 : Point n → Point n)
  exact Lp.coeFn_compMeasurePreserving U.val.1 (wholeSpaceIdPreserving n)

/-- Bounded inclusion of the actual homogeneous velocity graph into vector W^{r,∞}. -/
def vectorHomogeneousSobolevCLM {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) :
    VelocitySpace n k (Point n) →L[ℝ] W^{r,∞}(ℝ^n; Point n) :=
  closedGraphInclusion vectorHomogeneousBaseCLM
    (SobolevSpace.VectorValued.coordinateCLM (baseIndex n r))
    SobolevSpace.VectorValued.baseCoordinateCLM_injective (fun U => by
      obtain ⟨V, hV⟩ := exists_vector_homogeneous_sobolev hk U
      refine ⟨V, Lp.ext ?_⟩
      have hV' : (V.val (baseIndex n r) : Point n → Point n) =ᵐ[domainMeasure n Set.univ] U.val.1 := by
        simpa only [domainMeasure, Measure.restrict_univ] using hV
      exact hV'.trans (vectorHomogeneousBaseCLM_ae U).symm)

/-- The continuous inclusion preserves the original velocity class. -/
theorem vectorHomogeneousSobolevCLM_base_ae {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) (U : VelocitySpace n k (Point n)) :
    ((vectorHomogeneousSobolevCLM hk U).val (baseIndex n r) : Point n → Point n)
      =ᵐ[volume] U.val.1 := by
  have h : SobolevSpace.VectorValued.coordinateCLM (baseIndex n r)
      (vectorHomogeneousSobolevCLM hk U) = vectorHomogeneousBaseCLM U := by
    apply closedGraphInclusion_base
  have ha : ((vectorHomogeneousSobolevCLM hk U).val (baseIndex n r) : Point n → Point n)
      =ᵐ[domainMeasure n Set.univ] (vectorHomogeneousBaseCLM U : Point n → Point n) := by
    exact Filter.EventuallyEq.of_eq (congrArg (fun f : Lp (Point n) ∞ (domainMeasure n Set.univ) =>
      (f : Point n → Point n)) h)
  simpa only [domainMeasure, Measure.restrict_univ] using ha.trans (vectorHomogeneousBaseCLM_ae U)

/-- The manuscript's homogeneous inclusion for the velocity, with a uniform norm
constant and the original base retained: m>n/2+1 implies L∞∩dotH^{m+1} ⊂ W^{2,∞}. -/
theorem article_velocity_W2Infinity {n m : ℕ} [NeZero n]
    (hm : (n : ℝ) / 2 + 1 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : VelocitySpace n (m + 1) (Point n),
      ∃ V : W^{2,∞}(ℝ^n; Point n),
        (V.val (baseIndex n 2) : Point n → Point n) =ᵐ[volume] U.val.1 ∧ ‖V‖ ≤ C * ‖U‖ := by
  have hk : (n : ℝ) < 2 * (((m + 1 : ℕ) : ℝ) - (2 : ℕ)) := by
    push_cast
    linarith
  refine ⟨‖vectorHomogeneousSobolevCLM hk‖, norm_nonneg (vectorHomogeneousSobolevCLM hk), fun U => ?_⟩
  exact ⟨vectorHomogeneousSobolevCLM hk U, vectorHomogeneousSobolevCLM_base_ae hk U,
    (vectorHomogeneousSobolevCLM hk).le_opNorm U⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_vector_homogeneous_sobolev
#print axioms EAS.MixedSobolev.vectorHomogeneousSobolevCLM
#print axioms EAS.MixedSobolev.article_velocity_W2Infinity
