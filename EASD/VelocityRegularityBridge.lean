import EASD.VelocityHigherRows
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ}

def velocitySliceCLM (p : VelocityIndex n k) : VField n k →L[ℝ] DerivLp n 2 Set.univ :=
  wholeSpaceL2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((EuclideanSpace.proj p.2 : Point n →L[ℝ] ℝ).compLpL 2 volume).comp
      ((ContinuousLinearMap.proj p.1).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (graph n (k+1) (Point n)).subtypeL)))

theorem velocitySlice_differentiable (U : ℝ → VField n k) (p : VelocityIndex n k)
    {t : ℝ} (hd : DifferentiableAt ℝ U t) :
    DifferentiableAt ℝ (velocitySlice U p) t := by
  change DifferentiableAt ℝ ((velocitySliceCLM p) ∘ U) t
  exact (velocitySliceCLM p).differentiableAt.comp t hd

theorem velocityRow_regular (U : ℝ → VField n k) {t : ℝ}
    (hd : DifferentiableAt ℝ U t) (H : VelocitySpace n ((k+1)+2) (Point n))
    (he : (U t).val.1 = H.val.1) : VelocityRowRegular U t := by
  intro p
  refine ⟨velocitySlice_differentiable U p hd,?_⟩
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj p.2
  have hb : (mapHomogeneous L (U t)).val.1 = (mapHomogeneous L H).val.1 :=
    congrArg (fun f : Lp (Point n) ∞ (volume : Measure (Point n)) => L.compLp f) he
  exact scalar_word_H2 _ _ hb p.1

variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
include hk0 in
theorem physical_velocity_higher {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ (U : ℝ → VField n k) (R : ℝ → W^{k,2}(ℝ^n)) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε → ContinuousOn U (Set.Icc a b) → ContinuousOn R (Set.Icc a b) →
      ContinuousOn (fun s => ∫ y, |baseRepresentative (R s) y|) (Set.Icc a b) →
      (∀ s ∈ Set.Ioo a b, Integrable (baseRepresentative (R s))) →
      (∀ s ∈ Set.Ioo a b, PhysicalVelocityPDE hk σ U (R s) s ε) →
      (∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ U s) →
      (∀ s ∈ Set.Ioo a b, ∃ H : VelocitySpace n ((k+1)+2) (Point n), (U s).val.1 = H.val.1) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, physicalVelocityRate hk C K (U s) (R s) := by
  obtain ⟨C,K,hC,hK,h⟩ := physical_velocity_integrated hk0 hk hs hd
  refine ⟨C,K,hC,hK,fun U R a b ε hab hε hU hR hm hi hp ht hh => ?_⟩
  apply h U R a b ε hab hε hU hR hm hi hp
  intro t hmem
  obtain ⟨H,he⟩ := hh t hmem
  exact velocityRow_regular U (ht t hmem) H he

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocitySlice_differentiable
#print axioms EAS.HomogeneousEmbedding.velocityRow_regular
#print axioms EAS.HomogeneousEmbedding.physical_velocity_higher
