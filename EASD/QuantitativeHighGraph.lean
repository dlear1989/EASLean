import EASD.HighFrequencyNorms
import EASD.FrequencyGraphSplit
import PDE.Spaces.Sobolev.Fractional.WholeSpace.Plancherel

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped ENNReal SchwartzMap Sobolev BesselPotentialSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The real integer graph constructed from a high-frequency reconstruction
has the quantitative norm bound needed for the density commutator. -/
theorem real_high_frequency_graph_norm {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Fin n → Lp ℂ 2 (volume : Measure (Point n)),
      ∃ H : W^{k,2}(ℝ^n),
        baseRepresentative H =ᵐ[volume] (fun x =>
          ((𝓕⁻ (highFrequencyLp k g) : Lp ℂ 2 (volume : Measure (Point n))) x).re) ∧
        ‖H‖ ≤ C * ∑ j : Fin n, ‖g j‖ := by
  obtain ⟨B, hB, hbound⟩ := weighted_high_frequency_norm (n := n) k
  refine ⟨2 * toWkpSpaceNormBound n k * B, mul_nonneg (mul_nonneg (by norm_num) toWkpSpaceNormBound_nonneg) hB, fun g => ?_⟩
  let h : Lp ℂ 2 (volume : Measure (Point n)) := 𝓕⁻ (highFrequencyLp k g)
  have hm : TemperedDistribution.MemSobolev (k : ℝ) 2 (h : 𝓢'(Point n, ℂ)) := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact highFrequency_memSobolev k g
  let V := hm.toBesselPotentialSpace
  have hV : BesselPotentialSpace.toDistr V = (h : 𝓢'(Point n, ℂ)) :=
    hm.toBesselPotentialSpace_toDistr
  have hl2 : toL2Fun (Nat.cast_nonneg k) V = h := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using
      (toDistr_eq_toL2Fun (Nat.cast_nonneg k) V).symm.trans hV
  have hw : 𝓕 (BesselPotentialSpace.toLp V) = weightedHighFrequencyLp k g := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
    have he := (smulLeftCLM_fourier_toDist V).symm
    rw [hV, ← Lp.fourierInv_toTemperedDistribution_eq, fourier_fourierInv_eq] at he
    exact he.trans (highFrequency_weighted_identity k g)
  let Z := toComplexWkSpace V
  refine ⟨Z.re, ?_, ?_⟩
  · have hre := Complex.reCLM.coeFn_compLpL (Z.val (baseIndex n k))
    have hb := coeFn_toComplexWkSpace_base V
    rw [hl2] at hb
    simp only [domainMeasure, Measure.restrict_univ] at hre
    filter_upwards [hre, hb] with x hx hy
    exact hx.trans (congrArg Complex.re hy)
  · calc
      ‖Z.re‖ ≤ ‖Z‖ := Z.norm_re_le
      _ ≤ 2 * toWkpSpaceNormBound n k * ‖V‖ := norm_toComplexWkSpace_le V
      _ = 2 * toWkpSpaceNormBound n k * ‖weightedHighFrequencyLp k g‖ := by
        rw [← BesselPotentialSpace.norm_fourier_toLp_eq V, hw]
      _ ≤ 2 * toWkpSpaceNormBound n k * (B * ∑ j : Fin n, ‖g j‖) :=
        mul_le_mul_of_nonneg_left (hbound g) (mul_nonneg (by norm_num) toWkpSpaceNormBound_nonneg)
      _ = _ := by ring

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.real_high_frequency_graph_norm
