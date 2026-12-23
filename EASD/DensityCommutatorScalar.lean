import EASD.DensityTransportSplit

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The full scalar directional density commutator for the original bounded
homogeneous velocity: all derivative orders, exact weak test identity and
the manuscript's sharp gradient/density/top-velocity bound. -/
theorem density_commutator_scalar_estimate {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) ℝ) (R : W^{k+1,2}(ℝ^n))
      (α : List (Fin n)), α.length ≤ k+1 → ∀ j : Fin n,
      ∃ W : Lp ℝ 2 (volume : Measure (Point n)),
        (∀ φ : Test n, testPairing 2 φ W = densityTransportClasses U.val.1
          (homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) j U) R α j φ) ∧
        ‖W‖ ≤ C * ((∑ i : Fin n, ‖homogeneousGradientBaseCLM
          (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) i U‖) * ‖R‖ +
          densityGradientSize hk R * topWordEnergy U) := by
  have hm : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
  obtain ⟨K, hK, hsplit⟩ := density_frequency_split (n := n) hk
  obtain ⟨B, hB, hlow⟩ := low_density_cutoff_estimate (n := n) (m := k+1) hm cutoffSchwartz
  obtain ⟨D, hD, hhigh⟩ := high_density_uniform_estimate (n := n) hk
  refine ⟨B + D * K, add_nonneg hB (mul_nonneg hD hK), fun U R α hα j => ?_⟩
  obtain ⟨L, H, hs, hl, hHnorm, hHgrad⟩ := hsplit U
  obtain ⟨W, hw, hn⟩ := hhigh H R α hα j
  refine ⟨lowDensityCommutator L R α j + W, ?_, ?_⟩
  · intro φ
    rw [map_add, lowDensityCommutator_test (Nat.succ_pos k) L _
      (realLowCutoff_smooth cutoffSchwartz _) hl R α hα j φ, hw]
    exact (density_transport_test_split hk U L H R _
      (realLowCutoff_smooth cutoffSchwartz _) hl hs α j φ).symm
  · have hA : 0 ≤ ∑ i : Fin n, ‖homogeneousGradientBaseCLM hm i U‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hG : 0 ≤ densityGradientSize hk R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    calc
      _ ≤ ‖lowDensityCommutator L R α j‖ + ‖W‖ := norm_add_le _ _
      _ ≤ B * (∑ i : Fin n, ‖homogeneousGradientBaseCLM hm i U‖) * ‖R‖ +
          D * (densityGradientSize hk H * ‖R‖ + densityGradientSize hk R * ‖H‖) :=
        add_le_add (hlow U L hl R α hα j) hn
      _ ≤ B * (∑ i : Fin n, ‖homogeneousGradientBaseCLM hm i U‖) * ‖R‖ +
          D * ((K * ∑ i : Fin n, ‖homogeneousGradientBaseCLM hm i U‖) * ‖R‖ +
            densityGradientSize hk R * (K * topWordEnergy U)) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ hD
        exact add_le_add (mul_le_mul_of_nonneg_right hHgrad (norm_nonneg R))
          (mul_le_mul_of_nonneg_left hHnorm hG)
      _ ≤ _ := by
        have hz : 0 ≤ B * (densityGradientSize hk R * topWordEnergy U) :=
          mul_nonneg hB (mul_nonneg hG (Real.sqrt_nonneg _))
        nlinarith only [hz]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_commutator_scalar_estimate
