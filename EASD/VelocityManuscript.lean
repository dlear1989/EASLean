import EASD.VelocityManuscriptRate
open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

include hk0 in
/-- Integrated viscous velocity estimate with one constant independent of
viscosity. The weak equation uses the physical integral without a split. -/
theorem velocity_manuscript {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (U : ℝ → VField n k) (R : ℝ → W^{k,2}(ℝ^n))
      (r : ℝ → Lp ℝ 1 (volume : Measure (Point n))) (a b ε : ℝ),
      a ≤ b → 0 ≤ ε → ContinuousOn U (Set.Icc a b) → ContinuousOn R (Set.Icc a b) →
      ContinuousOn r (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, (r s : Point n → ℝ) =ᵐ[volume] baseRepresentative (R s)) →
      (∀ s ∈ Set.Ioo a b, PhysicalVelocityPDE hk σ U (R s) s ε) →
      (∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ U s) →
      (∀ s ∈ Set.Ioo a b, ∃ H : VelocitySpace n ((k+1)+2) (Point n), (U s).val.1 = H.val.1) →
      topWordEnergy (U b) ≤ topWordEnergy (U a) +
        ∫ s in a..b, C * manuscriptVelocityRate hk (U s) (R s) (r s) := by
  obtain ⟨C,K,hC,_,hb⟩ := physical_velocity_higher hk0 hk hs hd
  refine ⟨max C (velocityForceFactor n k * K),le_max_of_le_left hC,
    fun U R r a b ε hab hε hU hR hr he hp ht hh => ?_⟩
  have hm : ContinuousOn (fun s => ∫ y, |baseRepresentative (R s) y|) (Set.Icc a b) :=
    hr.norm.congr (fun s h => (density_L1_representative (r s) _ (he s h)).2)
  have hi (s : ℝ) (h : s ∈ Set.Ioo a b) :=
    (density_L1_representative (r s) _ (he s (Set.Ioo_subset_Icc_self h))).1
  apply (hb U R a b ε hab hε hU hR hm hi hp ht hh).trans
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on hab
  · exact (physicalVelocityRate_continuous hk C K hU hR hm).intervalIntegrable_of_Icc hab
  · exact (continuousOn_const.mul
      (manuscriptVelocityRate_continuous hk hU hR hr)).intervalIntegrable_of_Icc hab
  · exact fun s h => physicalVelocityRate_le hk (U s) (R s) (r s) (he s h) C K

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocity_manuscript
