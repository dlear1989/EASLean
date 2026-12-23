import EASD.WeakTransportTesting

open MeasureTheory SobolevSpace SobolevSpace.Approximation Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The complete distributional transport commutator is represented by the
constructed L2 remainder for the original weak homogeneous data. No smooth
representative, attained extremum or global L2 velocity is assumed. -/
theorem weakTransportRemainder_test {n k : ℕ} [NeZero n] (hk0 : 0 < k)
    (hk : (n : ℝ) < 2 * k) (a : Fin (k + 1) → Fin n) (j : Fin n)
    (U V : EAS.MixedSobolev.VelocitySpace n (k + 1) ℝ) (φ : EAS.MixedSobolev.Test n) :
    EAS.MixedSobolev.testPairing 2 φ (weakTransportRemainder hk0 hk a j U V) =
      weakTransportTestCLM hk a j φ U V := by
  let μ : Mollifier n := standardMollifier n
  have hK : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hU := scalar_homogeneous_mollification_tendsto hK μ U
  have hV := scalar_homogeneous_mollification_tendsto hK μ V
  have hL := (EAS.MixedSobolev.testPairing 2 φ).continuous.tendsto
    (weakTransportRemainder hk0 hk a j U V) |>.comp
      (weakTransportRemainder_mollification_tendsto hk0 hk a j μ U V)
  have hR := ((weakTransportTestCLM_continuous hk a j φ).tendsto (U, V)).comp (hU.prodMk_nhds hV)
  apply tendsto_nhds_unique hL
  apply hR.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  change weakTransportTestCLM hk a j φ
    (EAS.MixedSobolev.mollifyVelocityReal μ ε U) (EAS.MixedSobolev.mollifyVelocityReal μ ε V) =
    EAS.MixedSobolev.testPairing 2 φ
      (weakTransportRemainder hk0 hk a j (EAS.MixedSobolev.mollifyVelocityReal μ ε U)
        (EAS.MixedSobolev.mollifyVelocityReal μ ε V))
  simp only [EAS.MixedSobolev.mollifyVelocityReal, dite_eq_left hεpos]
  symm
  exact weakTransportRemainder_test_smooth hk0 hk a j
    (EAS.MixedSobolev.mollifyVelocity μ hεpos U) (EAS.MixedSobolev.mollifyVelocity μ hεpos V)
    (mollifyVector μ ε U.val.1) (mollifyVector μ ε V.val.1)
    (mollifyVector_contDiff_of_pos μ hεpos U.val.1 ((Lp.memLp U.val.1).locallyIntegrable le_top))
    (mollifyVector_contDiff_of_pos μ hεpos V.val.1 ((Lp.memLp V.val.1).locallyIntegrable le_top))
    (EAS.MixedSobolev.mollifyBase_ae μ hεpos U.val.1)
    (EAS.MixedSobolev.mollifyBase_ae μ hεpos V.val.1) φ

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.weakTransportRemainder_test
