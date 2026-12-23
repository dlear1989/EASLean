import EASD.PhysicalAlignmentPDE
import EASD.DensityRateContinuity
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}
variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
open EAS.HomogeneousEmbedding

theorem alignmentRate_continuousOn {U : ℝ → VField n k} {R : ℝ → W^{k,2}(ℝ^n)} {I : Set ℝ}
    (hU : ContinuousOn U I) (hR : ContinuousOn R I)
    (hm : ContinuousOn (fun s => ∫ y, |baseRepresentative (R s) y|) I) :
    ContinuousOn (fun s => alignmentRate hk (U s) (R s)) I := by
  have he := topWordEnergy_continuous.comp_continuousOn hU
  have hv : ContinuousOn (fun s => ‖(U s).val.1‖) I :=
    ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hU).norm
  unfold alignmentRate nearDataRate farDataRate
  simp only [densityBoundedClass_eq_operator]
  exact ((((weakJacobianSize_continuous hk).comp_continuousOn hU).mul hR.norm).add
    (((sobolevBoundedBaseCLM hk).continuous.comp_continuousOn hR).norm.mul he)).add
      (hm.mul (hv.add he))

def VelocityRowRegular (U : ℝ → VField n k) (t : ℝ) : Prop :=
  ∀ p, DifferentiableAt ℝ (velocitySlice U p) t ∧
    ∃ W : W^{2,2}(ℝ^n), velocitySlice U p t =
      wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) W)

def physicalVelocityRate (C K : ℝ) (U : VField n k) (R : W^{k,2}(ℝ^n)) :=
  C * weakJacobianSize hk U * topWordEnergy U +
    velocityForceFactor n k * (K * alignmentRate hk U R)

include hk0 in
theorem physical_velocity_integrated (hs : 0 < σ) (hd : σ < n) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ (U : ℝ → VField n k) (R : ℝ → W^{k,2}(ℝ^n)) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε → ContinuousOn U (Icc a b) → ContinuousOn R (Icc a b) →
      ContinuousOn (fun s => ∫ y, |baseRepresentative (R s) y|) (Icc a b) →
      (∀ s ∈ Ioo a b, Integrable (baseRepresentative (R s))) →
      (∀ s ∈ Ioo a b, PhysicalVelocityPDE hk σ U (R s) s ε) →
      (∀ s ∈ Ioo a b, VelocityRowRegular U s) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, physicalVelocityRate hk C K (U s) (R s) := by
  classical
  obtain ⟨K,hK,hf⟩ := physical_velocity_force hk0 hk hs hd
  obtain ⟨C,hC,hv⟩ := viscous_velocity_integrated hk0 hk
  refine ⟨C,K,hC,hK,fun U R a b ε hab hε hU hR hm hi hp hr => ?_⟩
  have he (s : ℝ) : ∃ F : VField n k, s ∈ Ioo a b →
      ViscousVelocityPDE hk U F s ε ∧ topWordEnergy F ≤ K * alignmentRate hk (U s) (R s) := by
    by_cases h : s ∈ Ioo a b
    · obtain ⟨F,hF⟩ := hf U (R s) s ε (hi s h) (hp s h)
      exact ⟨F,fun _ => hF⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose F hF using he
  have ht := topWordEnergy_continuous.comp_continuousOn hU
  apply hv U F (fun s => K * alignmentRate hk (U s) (R s)) a b ε hab hε ht
    (fun s h => velocity_rows_from_pde hk0 hk U (F s) s ε (hF s h).1 (hr s h))
    (fun s h => (hF s h).2)
  exact (((continuousOn_const.mul ((weakJacobianSize_continuous hk).comp_continuousOn hU)).mul ht).add
    (continuousOn_const.mul (continuousOn_const.mul
      (alignmentRate_continuousOn hk hU hR hm)))).integrableOn_Icc

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.alignmentRate_continuousOn
#print axioms EAS.HomogeneousInterpolation.physical_velocity_integrated
