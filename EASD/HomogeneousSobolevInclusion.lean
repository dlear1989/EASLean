import EASD.HomogeneousRegularity
import EASD.HomogeneousUniformBridge
import EASD.ClosedGraphInclusion
import PDE.Spaces.Sobolev.GraphSpace.Representatives.Classical
import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
import PDE.FDeriv.PartialDeriv.Norm

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

/-- The bounded homogeneous scalar datum defines a genuine W^{r,∞} graph element,
with the same zero-order class. This is obtained from the constructed C^r
representative and bounded derivatives, rather than assumed as an embedding. -/
theorem exists_homogeneous_sobolev {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) (U : VelocitySpace n k ℝ) :
    ∃ V : W^{r,∞}(ℝ^n),
      (V.val (baseIndex n r) : Point n → ℝ) =ᵐ[volume] U.val.1 := by
  let v : Fin n → Lp ℝ 2 (volume : Measure (Point n)) := fun j => U.val.2 (fun _ => j)
  have hv (j : Fin n) : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) U.val.1 (v j) := by
    have h := (mem_graph_iff_weak U.val).mp U.property (fun _ => j)
    simpa only [List.ofFn_const] using h
  obtain ⟨b, _, hbr, hae, hbound⟩ := EAS.HomogeneousEmbedding.bounded_homogeneous_bounded_regular
    hk (Complex.ofRealCLM.compLp U.val.1) (fun j => Complex.ofRealCLM.compLp (v j))
    (fun j => EAS.HomogeneousEmbedding.mapped_weak_derivative Complex.ofRealCLM _ _ _ (hv j))
  let f : Point n → ℝ := fun x => (b x).re
  have hfr : ContDiff ℝ r f := Complex.reCLM.contDiff.comp hbr
  have hf : (U.val.1 : Point n → ℝ) =ᵐ[volume] f := by
    filter_upwards [hae, Complex.ofRealCLM.coeFn_compLp U.val.1] with x hx hy
    exact congrArg Complex.re (hy.symm.trans hx)
  have hmem (a : DerivIndex n r) :
      MemLp (PDE.iteratedPartialDeriv a.toList f) ∞ (domainMeasure n Set.univ) := by
    obtain ⟨C, _, hC⟩ := hbound a.toList.length a.toList_length_le
    have hpartial : Continuous (PDE.iteratedPartialDeriv a.toList f) :=
      (PDE.contDiff_iteratedPartialDeriv_of_le hfr a.toList a.toList_length_le).continuous
    apply memLp_top_of_bound hpartial.aestronglyMeasurable (‖Complex.reCLM‖ * C)
    filter_upwards [] with x
    calc
      _ ≤ ‖iteratedFDeriv ℝ a.toList.length f x‖ :=
        PDE.norm_iteratedPartialDeriv_le_norm_iteratedFDeriv a.toList
          (hfr.contDiffAt.of_le (by exact_mod_cast a.toList_length_le))
      _ ≤ ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ a.toList.length b x‖ :=
        Complex.reCLM.norm_iteratedFDeriv_comp_left hbr.contDiffAt
          (by exact_mod_cast a.toList_length_le)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  obtain ⟨V, hV⟩ := exists_of_contDiffOn_memLp isOpen_univ hfr.contDiffOn hmem
  refine ⟨V, ?_⟩
  have hbase := hV (baseIndex n r)
  simp only [baseIndex_toList, PDE.iteratedPartialDeriv] at hbase
  have hbase' : (V.val (baseIndex n r) : Point n → ℝ) =ᵐ[volume] f := by
    simpa only [domainMeasure, Measure.restrict_univ] using hbase
  exact hbase'.trans hf.symm

/-- The identity identifies whole-space volume with the restricted domain measure. -/
theorem wholeSpaceIdPreserving (n : ℕ) :
    MeasurePreserving (id : Point n → Point n) (domainMeasure n Set.univ) volume := by
  simpa only [domainMeasure, Measure.restrict_univ] using
    (MeasurePreserving.id (volume : Measure (Point n)))

/-- Base coordinate of the homogeneous graph in the common whole-space L∞ quotient. -/
def homogeneousBaseCLM {n k : ℕ} :
    VelocitySpace n k ℝ →L[ℝ] Lp ℝ ∞ (domainMeasure n Set.univ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (wholeSpaceIdPreserving n)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ (Lp ℝ ∞ (volume : Measure (Point n)))
      ((Fin k → Fin n) → Lp ℝ 2 (volume : Measure (Point n)))).comp (graph n k ℝ).subtypeL)

theorem homogeneousBaseCLM_ae {n k : ℕ} (U : VelocitySpace n k ℝ) :
    (homogeneousBaseCLM U : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] U.val.1 := by
  change (Lp.compMeasurePreserving id (wholeSpaceIdPreserving n) U.val.1 : Point n → ℝ)
    =ᵐ[domainMeasure n Set.univ] (U.val.1 : Point n → ℝ)
  exact Lp.coeFn_compMeasurePreserving U.val.1 (wholeSpaceIdPreserving n)

/-- The set-theoretic homogeneous Sobolev inclusion is continuous by the closed
graph theorem. Its bound depends on n,k,r, not on the datum. -/
def homogeneousSobolevCLM {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) : VelocitySpace n k ℝ →L[ℝ] W^{r,∞}(ℝ^n) :=
  closedGraphInclusion homogeneousBaseCLM wkpBaseCoordinateCLM
    (wkpBaseCoordinateCLM_injective isOpen_univ) (fun U => by
      obtain ⟨V, hV⟩ := exists_homogeneous_sobolev hk U
      refine ⟨V, Lp.ext ?_⟩
      have hV' : (V.val (baseIndex n r) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ] U.val.1 := by
        simpa only [domainMeasure, Measure.restrict_univ] using hV
      exact hV'.trans (homogeneousBaseCLM_ae U).symm)


/-- A single finite constant controls the complete W^{r,∞} norm of every scalar
bounded homogeneous datum in its original Banach graph norm. -/
theorem homogeneous_sobolev_norm_bound {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : VelocitySpace n k ℝ,
      ‖homogeneousSobolevCLM hk U‖ ≤ C * ‖U‖ :=
  ⟨‖homogeneousSobolevCLM hk‖, norm_nonneg (homogeneousSobolevCLM hk), (homogeneousSobolevCLM hk).le_opNorm⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.exists_homogeneous_sobolev
#print axioms EAS.MixedSobolev.homogeneousSobolevCLM
#print axioms EAS.MixedSobolev.homogeneous_sobolev_norm_bound
