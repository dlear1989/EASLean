import EASD.AlignmentNearEnergy
import EASD.VelocityViscousIntegral

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

omit [NeZero n] in
theorem velocity_energy_triangle (U V : VField n k) :
    topWordEnergy (U+V) ≤ topWordEnergy U + topWordEnergy V := by
  let T := fun W : VField n k => (WithLp.toLp 2 W.val.2 :
    PiLp 2 (fun _ : Fin (k+1) → Fin n => VectorL2 n))
  have he (W : VField n k) : topWordEnergy W = ‖T W‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (T W)), PiLp.norm_sq_eq_of_L2]
    rfl
  rw [he, he, he]
  exact norm_add_le (T U) (T V)

def NearPartTest (σ : ℝ) (U F Z : VField n k) (R : W^{k,2}(ℝ^n)) : Prop :=
  ∀ j, NearGradientIdentity hk σ U R j
    ((EuclideanSpace.proj j : Point n →L[ℝ] ℝ).compLp (F-Z).val.1)

include hk0 in
theorem velocity_source_split {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U F Z : VField n k) (R : W^{k,2}(ℝ^n)),
      NearPartTest hk σ U F Z R →
      topWordEnergy F ≤ C * nearDataRate hk U R + topWordEnergy Z := by
  obtain ⟨C,hC,hb⟩ := near_energy_of_test hk0 hk hs hd
  refine ⟨C,hC,fun U F Z R ht => ?_⟩
  obtain ⟨V,hV,hv⟩ := hb U R (F-Z).val.1 ht
  have he : V = F - Z := velocity_base_injective hV
  rw [he] at hv
  have hh := velocity_energy_triangle (F-Z) Z
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add_left hv _)

/-- Integrated velocity bound for the split force. The remaining analytic
inputs are explicit: the first-order near identity and a far-field bound. -/
theorem viscous_velocity_split_integrated {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ (U F Z : ℝ → VField n k) (R : ℝ → W^{k,2}(ℝ^n)) (L : ℝ → ℝ) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε →
      ContinuousOn (fun s => topWordEnergy (U s)) (Set.Icc a b) →
      (∀ s ∈ Set.Ioo a b, ViscousVelocityRows hk0 hk U (F s) s ε) →
      (∀ s ∈ Set.Ioo a b, NearPartTest hk σ (U s) (F s) (Z s) (R s)) →
      (∀ s ∈ Set.Ioo a b, topWordEnergy (Z s) ≤ L s) →
      IntegrableOn (fun s => C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
        velocityForceFactor n k * (K * nearDataRate hk (U s) (R s) + L s)) (Set.Icc a b) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, C * weakJacobianSize hk (U s) * topWordEnergy (U s) +
          velocityForceFactor n k * (K * nearDataRate hk (U s) (R s) + L s) := by
  obtain ⟨C,hC,hv⟩ := viscous_velocity_integrated hk0 hk
  obtain ⟨K,hK,hf⟩ := velocity_source_split hk0 hk hs hd
  refine ⟨C,K,hC,hK,fun U F Z R L a b ε hab hε hc hp ht hl hi => ?_⟩
  apply hv U F (fun s => K * nearDataRate hk (U s) (R s) + L s) a b ε hab hε hc hp _ hi
  intro s h
  exact (hf _ _ _ _ (ht s h)).trans (add_le_add_right (hl s h) _)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocity_energy_triangle
#print axioms EAS.HomogeneousEmbedding.velocity_source_split
#print axioms EAS.HomogeneousEmbedding.viscous_velocity_split_integrated
