import EASD.HomogeneousDerivativeOperator
import EASD.CompleteDataApproximation

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg
  SobolevSpace.Approximation Filter Set
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Strong graph approximation for real scalar homogeneous data, with uniform
continuity deduced from the genuine derivatives. -/
theorem scalar_homogeneous_mollification_tendsto {n k : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (μ : Mollifier n)
    (U : EAS.MixedSobolev.VelocitySpace n k ℝ) :
    Tendsto (fun ε => EAS.MixedSobolev.mollifyVelocityReal μ ε U)
      (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  have hv (j : Fin n) : VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) U.val.1 (U.val.2 (fun _ => j)) := by
    simpa only [List.ofFn_const] using
      (EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property (fun _ => j)
  obtain ⟨b, hb, hae⟩ := EAS.HomogeneousEmbedding.bounded_homogeneous_real_uniform
    hk U.val.1 (fun j => U.val.2 (fun _ => j)) hv
  exact EAS.MixedSobolev.mollifyVelocityReal_tendsto μ U b hae hb

/-- The actual smooth mollified derivatives converge strongly in every sharp
homogeneous interpolation space, including LInfinity at zero and L2 at the top.
The continuous operator fixes their canonical Lp classes and their weak identity. -/
theorem homogeneous_derivative_approximation {n k : ℕ} [NeZero n]
    (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (α : List (Fin n)) (hα : α.length ≤ k)
    [Fact (1 ≤ derivativeExponent k α.length)] :
    ∃ D : EAS.MixedSobolev.VelocitySpace n k ℝ →L[ℝ]
        Lp ℝ (derivativeExponent k α.length) (volume : Measure (Point n)),
      (∀ U, HasWeakDerivativeOn Set.univ α U.val.1 (D U)) ∧
      (∀ (μ : Mollifier n) (ε : ℝ) (hε : 0 < ε) (U : EAS.MixedSobolev.VelocitySpace n k ℝ),
        (D (EAS.MixedSobolev.mollifyVelocity μ hε U) : Point n → ℝ) =ᵐ[volume]
          PDE.iteratedPartialDeriv α (mollifyVector μ ε U.val.1)) ∧
      (∀ (μ : Mollifier n) (U : EAS.MixedSobolev.VelocitySpace n k ℝ),
        Tendsto (fun ε => D (EAS.MixedSobolev.mollifyVelocityReal μ ε U))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (D U))) := by
  obtain ⟨D, hD⟩ := exists_homogeneous_derivative_CLM (n := n) hk0 α hα
  refine ⟨D, hD, ?_, ?_⟩
  · intro μ ε hε U
    have hb : ((EAS.MixedSobolev.mollifyVelocity μ hε U).val.1 : Point n → ℝ)
        =ᵐ[volume] mollifyVector μ ε U.val.1 :=
      EAS.MixedSobolev.mollifyBase_ae μ hε U.val.1
    have hs := mollifyVector_contDiff_of_pos μ hε U.val.1
      ((Lp.memLp U.val.1).locallyIntegrable le_top)
    have hw : HasWeakDerivativeOn Set.univ α (EAS.MixedSobolev.mollifyVelocity μ hε U).val.1
        (PDE.iteratedPartialDeriv α (mollifyVector μ ε U.val.1)) := by
      apply (hasWeakDerivativeOn_iteratedPartialDeriv hs α).congr_ae
      · simpa only [domainMeasure, Measure.restrict_univ] using hb.symm
      · exact Filter.EventuallyEq.rfl
    simpa only [domainMeasure, Measure.restrict_univ] using
      (hD (EAS.MixedSobolev.mollifyVelocity μ hε U)).unique_ae isOpen_univ hw
  · intro μ U
    exact (D.continuous.tendsto U).comp (scalar_homogeneous_mollification_tendsto hk μ U)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.scalar_homogeneous_mollification_tendsto
#print axioms EAS.HomogeneousInterpolation.homogeneous_derivative_approximation
