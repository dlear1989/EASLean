import EASD.HomogeneousProductOperator
import EASD.ShiftedHomogeneousGraph

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open scoped ENNReal Sobolev Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The bounded first derivative supplied by the homogeneous W1Infinity inclusion. -/
def homogeneousGradientBaseCLM {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ]
      Lp ℝ ∞ (volume : Measure (Point n)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (show MeasurePreserving (id : Point n → Point n)
    volume (domainMeasure n Set.univ) from by
      simpa only [domainMeasure, Measure.restrict_univ] using
        MeasurePreserving.id (volume : Measure (Point n)))).toContinuousLinearMap.comp
    ((wkpCoordinateCLM (p := ∞) (Ω := Set.univ) (derivIndexOfList [i] (by simp : [i].length ≤ 1))).comp
      (EAS.MixedSobolev.homogeneousSobolevCLM (by push_cast; linarith)))

/-- The first-derivative operator is a genuine weak derivative of the original base. -/
theorem homogeneousGradientBaseCLM_weak {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n)
    (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    HasWeakDerivativeOn Set.univ [i] U.val.1 (homogeneousGradientBaseCLM hk i U) := by
  have hK : (n : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) - (1 : ℕ)) := by push_cast; linarith
  let V : W^{1,∞}(ℝ^n) := EAS.MixedSobolev.homogeneousSobolevCLM hK U
  have he : wkpBaseCoordinateCLM V = EAS.MixedSobolev.homogeneousBaseCLM U := by
    apply EAS.MixedSobolev.closedGraphInclusion_base
  have hb : (V.val (baseIndex n 1) : Point n → ℝ) =ᵐ[domainMeasure n Set.univ]
      U.val.1 :=
    (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ ∞ (domainMeasure n Set.univ) =>
      (f : Point n → ℝ)) he)).trans (EAS.MixedSobolev.homogeneousBaseCLM_ae U)
  have hd : (homogeneousGradientBaseCLM hk i U : Point n → ℝ) =ᵐ[volume]
      (V.val (derivIndexOfList [i] (by simp)) : Point n → ℝ) := by
    exact Lp.coeFn_compMeasurePreserving _ _
  apply (V.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae hb
  simpa only [domainMeasure, Measure.restrict_univ] using hd.symm

/-- The first derivative is a continuous map to the complete homogeneous graph
of one lower order, including all original top derivative coordinates. -/
def homogeneousGradientCLM {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ →L[ℝ]
      EAS.MixedSobolev.VelocitySpace n k ℝ :=
  EAS.MixedSobolev.closedGraphInclusion (homogeneousGradientBaseCLM hk i)
    homogeneousBaseVolumeCLM homogeneousBaseVolumeCLM_injective (fun U => by
      obtain ⟨V, hb, _⟩ := EAS.MixedSobolev.exists_shifted_homogeneous_graph U i
        (homogeneousGradientBaseCLM hk i U) (homogeneousGradientBaseCLM_weak hk i U)
      exact ⟨V, hb⟩)

theorem homogeneousGradientCLM_base {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n)
    (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    (homogeneousGradientCLM hk i U).val.1 = homogeneousGradientBaseCLM hk i U := by
  change homogeneousBaseVolumeCLM (homogeneousGradientCLM hk i U) = homogeneousGradientBaseCLM hk i U
  apply EAS.MixedSobolev.closedGraphInclusion_base

/-- The reduced graph retains exactly the prescribed original derivatives. -/
theorem homogeneousGradientCLM_top {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n)
    (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (a : Fin k → Fin n) :
    (homogeneousGradientCLM hk i U).val.2 a = U.val.2 (Fin.cons i a) := by
  obtain ⟨V, hb, ht⟩ := EAS.MixedSobolev.exists_shifted_homogeneous_graph U i
    (homogeneousGradientBaseCLM hk i U) (homogeneousGradientBaseCLM_weak hk i U)
  have he : homogeneousGradientCLM hk i U = V := by
    apply EAS.MixedSobolev.velocity_base_injective
    exact (homogeneousGradientCLM_base hk i U).trans hb.symm
  rw [he]
  exact ht a

/-- For smooth representatives this is the actual classical gradient component. -/
theorem homogeneousGradientCLM_smooth_base_ae {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n)
    (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (u : Point n → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hU : (U.val.1 : Point n → ℝ) =ᵐ[volume] u) :
    ((homogeneousGradientCLM hk i U).val.1 : Point n → ℝ) =ᵐ[volume] PDE.partialDeriv i u := by
  rw [homogeneousGradientCLM_base]
  have hw : HasWeakDerivativeOn Set.univ [i] U.val.1 (PDE.partialDeriv i u) := by
    apply (hasWeakDerivativeOn_iteratedPartialDeriv hu [i]).congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hU.symm
    · exact Filter.EventuallyEq.rfl
  simpa only [domainMeasure, Measure.restrict_univ] using
    (homogeneousGradientBaseCLM_weak hk i U).unique_ae isOpen_univ hw

/-- The complete reduced homogeneous gradient graph converges strongly under
mollification, not just its individual pointwise representatives. -/
theorem homogeneousGradientCLM_mollification_tendsto {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (i : Fin n) (μ : Mollifier n)
    (U : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) :
    Filter.Tendsto (fun ε => homogeneousGradientCLM hk i (EAS.MixedSobolev.mollifyVelocityReal μ ε U))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (homogeneousGradientCLM hk i U)) := by
  have hK : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact ((homogeneousGradientCLM hk i).continuous.tendsto U).comp
    (scalar_homogeneous_mollification_tendsto hK μ U)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.homogeneousGradientBaseCLM_weak
#print axioms EAS.HomogeneousInterpolation.homogeneousGradientCLM
#print axioms EAS.HomogeneousInterpolation.homogeneousGradientCLM_top
#print axioms EAS.HomogeneousInterpolation.homogeneousGradientCLM_smooth_base_ae

#print axioms EAS.HomogeneousInterpolation.homogeneousGradientCLM_mollification_tendsto
