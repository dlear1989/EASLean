import GeneralWeighted
import EASD.QuantitativeHighGraph
import EASD.LowCutoffPositiveWords

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace Convolution

namespace EAS.HomogeneousEmbedding
noncomputable section

theorem general_high_pass {n : ℕ} [NeZero n] (χ : 𝓢(Point n, ℂ)) {r : ℝ} (hr : 0 < r)
    (hc : ∀ ξ, ‖ξ‖ < r → χ ξ = 1) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Lp ℂ ⊤ (volume : Measure (Point n)))
      (v : Fin n → Lp ℂ 2 (volume : Measure (Point n))),
      (∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) →
      ∃ V : H^{(k : ℝ)}(ℝ^n),
        BesselPotentialSpace.toDistr V =
          ((u - lowCutoffClass χ u : Lp ℂ ∞ volume) : 𝓢'(Point n, ℂ)) ∧
        ‖V‖ ≤ B * ∑ j : Fin n, ‖v j‖ := by
  obtain ⟨B,hB,h⟩ := arbitrary_weighted_bound χ hr hc k
  refine ⟨B,hB,fun u v hv => ?_⟩
  obtain ⟨G,he,hg⟩ := h u v hv
  let T := TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ) (𝓕 (u : 𝓢'(Point n, ℂ)))
  have hm : TemperedDistribution.MemSobolev (k : ℝ) 2 (𝓕⁻ T) := by
    refine TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr ⟨G,?_⟩
    rw [fourier_fourierInv_eq]
    exact he
  let V := hm.toBesselPotentialSpace
  have hV : BesselPotentialSpace.toDistr V = 𝓕⁻ T := hm.toBesselPotentialSpace_toDistr
  refine ⟨V,?_,?_⟩
  · rw [hV]
    change 𝓕⁻ T = (Lp.toTemperedDistributionCLM ℂ volume ∞) (u - lowCutoffClass χ u)
    rw [map_sub]
    change 𝓕⁻ T = (u : 𝓢'(Point n, ℂ)) - (lowCutoffClass χ u : 𝓢'(Point n, ℂ))
    rw [lowCutoffClass_distribution]
    simp only [TemperedDistribution.convolutionSchwartzCLM, ContinuousLinearMap.comp_apply,
      fourier_fourierInv_eq]
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
      (cutoff_distribution_split χ (u : 𝓢'(Point n, ℂ))).symm))
  · have hw : 𝓕 (BesselPotentialSpace.toLp V) = G := by
      apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
      have e := (smulLeftCLM_fourier_toDist V).symm
      rw [hV,fourier_fourierInv_eq] at e
      exact e.trans he
    rwa [← BesselPotentialSpace.norm_fourier_toLp_eq V,hw]

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.general_high_pass
