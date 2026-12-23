import EASD.RealHighCutoffMixedOrder
import EASD.QuantitativeFrequencySplit
import EASD.VelocityTopEnergy

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The density commutator uses the high part in Hm, retaining the original
velocity order m+1. Both the high Hm norm and its weak gradient are controlled
by the original velocity data, without assuming the velocity itself in L2. -/
theorem density_frequency_split {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+2) ℝ),
      ∃ L : W^{k+1,∞}(ℝ^n), ∃ H : W^{k+1,2}(ℝ^n),
        (U.val.1 : Point n → ℝ) =ᵐ[volume] (fun x => baseRepresentative L x + baseRepresentative H x) ∧
        baseRepresentative L =ᵐ[volume] realLowCutoff cutoffSchwartz (Complex.ofRealCLM.compLp U.val.1) ∧
        ‖H‖ ≤ C * topWordEnergy U ∧
        densityGradientSize hk H ≤ C * ∑ i : Fin n,
          ‖homogeneousGradientBaseCLM (by push_cast; linarith : (n : ℝ) < 2 * (k+1 : ℕ)) i U‖ := by
  obtain ⟨K, hK, hsplit⟩ := real_frequency_graph_split_norm (n := n) (k := k+2) (m := k+1)
  let D : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ (cutoffSchwartz : 𝓢(Point n, ℂ))) y‖)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max (K * n) D, (mul_nonneg hK (Nat.cast_nonneg n)).trans (le_max_left _ _), fun U => ?_⟩
  obtain ⟨L, F, hbase, hlow, hnorm⟩ := hsplit U
  let H : W^{k+1,2}(ℝ^n) := lowerOrderCLM (Nat.le_succ (k+1)) F
  have hHb : baseRepresentative H = baseRepresentative F := baseRepresentative_lowerOrderCLM _ F
  have hbas : (U.val.1 : Point n → ℝ) =ᵐ[volume] fun x => baseRepresentative L x + baseRepresentative H x := by
    simpa only [hHb] using hbase
  have hphys : baseRepresentative L =ᵐ[volume] realLowCutoff cutoffSchwartz (Complex.ofRealCLM.compLp U.val.1) := hlow
  have hhigh : baseRepresentative H =ᵐ[volume] fun x => U.val.1 x -
      realLowCutoff cutoffSchwartz (Complex.ofRealCLM.compLp U.val.1) x := by
    filter_upwards [hbas, hphys] with x hx hy
    rw [hy] at hx
    linarith
  refine ⟨L, H, hbas, hphys, ?_, ?_⟩
  · have htop (i : Fin n) : ‖U.val.2 (fun _ => i)‖ ≤ topWordEnergy U := by
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (s := Finset.univ) (fun a _ => sq_nonneg ‖U.val.2 a‖)
        (Finset.mem_univ (fun _ => i))
    calc
      ‖H‖ ≤ ‖F‖ := norm_lowerOrderCLM_apply_le _ F
      _ ≤ K * ∑ i : Fin n, ‖U.val.2 (fun _ => i)‖ := hnorm
      _ ≤ K * (n * topWordEnergy U) := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum (fun i _ => htop i)).trans_eq (by simp)) hK
      _ = (K * n) * topWordEnergy U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · have hdim : (n : ℝ) < 2 * (k+1 : ℕ) := by push_cast; linarith
    calc
      densityGradientSize hk H ≤ D * ∑ i : Fin n, ‖homogeneousGradientBaseCLM hdim i U‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => real_high_graph_gradient_bound_mixed hk hdim cutoffSchwartz U H hhigh i)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_frequency_split
