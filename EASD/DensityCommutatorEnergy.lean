import EASD.DensityJetEnergy

open MeasureTheory SobolevSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

set_option maxHeartbeats 2000000 in
/-- The actual density commutator source has the manuscript's energy pairing
bound, ready for the temporal Hm estimate. All distributional identities are
retained in the conclusion; no energy balance is assumed for this spatial bound. -/
theorem density_commutator_energy_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : DensitySpace n (k+1)) (U : VelocitySpace n (k+2) (Point n)),
      ∃ W : JetIndex n (k+1) → Lp ℝ 2 (volume : Measure (Point n)),
        (∀ (a : JetIndex n (k+1)) (φ : Test n), testPairing 2 φ (W a) = ∑ j : Fin n,
          densityTransportClasses (mapHomogeneous (EuclideanSpace.proj j) U).val.1
            (homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j
              (mapHomogeneous (EuclideanSpace.proj j) U)) (densityHGraphCLM R) (jetWord a) j φ) ∧
        |∑ a : JetIndex n (k+1), ⟪sobolevWordVolumeCLM (jetWord a) (densityHGraphCLM R), W a⟫_ℝ| ≤
          C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * ‖R.val.1‖ ^ 2 +
            densityGradientSize hk (densityHGraphCLM R) * topWordEnergy U * ‖R.val.1‖) := by
  obtain ⟨C, hC, hb⟩ := density_commutator_data_estimate (n := n) hk
  refine ⟨C, hC, fun R U => ?_⟩
  obtain ⟨W, hw, hn⟩ := hb R U
  refine ⟨W, hw, ?_⟩
  have hp := densityJet_source_pairing_bound (densityHGraphCLM R) W
  rw [norm_densityHGraph R] at hp
  calc
    _ ≤ ‖R.val.1‖ * ∑ a : JetIndex n (k+1), ‖W a‖ := hp
    _ ≤ ‖R.val.1‖ * (C * (weakJacobianSize (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) U * ‖R.val.1‖ +
        densityGradientSize hk (densityHGraphCLM R) * topWordEnergy U)) := by
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_commutator_energy_estimate
