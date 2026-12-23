import EASD.VelocityFromPDE
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

open SobolevSpace.VectorValued

include hk0 in
theorem velocity_integrated_from_pde {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ (U F Z : ℝ → VField n k) (R : ℝ → W^{k,2}(ℝ^n)) (L : ℝ → ℝ) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε →
      ContinuousOn (fun s => topWordEnergy (U s)) (Set.Icc a b) →
      (∀ s ∈ Set.Ioo a b, ViscousVelocityPDE hk U (F s) s ε) →
      (∀ s ∈ Set.Ioo a b, ∀ p, DifferentiableAt ℝ (velocitySlice U p) s ∧
        ∃ W : W^{2,2}(ℝ^n), velocitySlice U p s =
          wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)) →
      (∀ s ∈ Set.Ioo a b, NearPartTest hk σ (U s) (F s) (Z s) (R s)) →
      (∀ s ∈ Set.Ioo a b, topWordEnergy (Z s) ≤ L s) →
      IntegrableOn (fun s => C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
        velocityForceFactor n k * (K * nearDataRate hk (U s) (R s) + L s)) (Set.Icc a b) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
          velocityForceFactor n k * (K * nearDataRate hk (U s) (R s) + L s) := by
  obtain ⟨C,K,hC,hK,h⟩ := viscous_velocity_split_integrated hk0 hk hs hd
  refine ⟨C,K,hC,hK,fun U F Z R L a b ε hab hε hc hp hr => ?_⟩
  exact h U F Z R L a b ε hab hε hc
    (fun s hs => velocity_rows_from_pde hk0 hk U (F s) s ε (hp s hs) (hr s hs))

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocity_integrated_from_pde
