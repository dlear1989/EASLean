import EASD.QuantitativeHighGraph
import EASD.ScaledFrequencySplit

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Convolution SchwartzMap Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual low/high graph split, now with the high Hk norm controlled
solely by the original pure top weak derivatives. -/
theorem real_frequency_graph_split_norm {n k m : ℕ} [NeZero n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k ℝ),
      ∃ L : W^{m,∞}(ℝ^n), ∃ H : W^{k,2}(ℝ^n),
        (U.val.1 : Point n → ℝ) =ᵐ[volume] (fun x => baseRepresentative L x + baseRepresentative H x) ∧
        baseRepresentative L =ᵐ[volume] (fun x =>
          (((𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            (Complex.ofRealCLM.compLp U.val.1)) x).re) ∧
        ‖H‖ ≤ C * ∑ j : Fin n, ‖U.val.2 (fun _ => j)‖ := by
  obtain ⟨C, hC, hnorm⟩ := real_high_frequency_graph_norm (n := n) k
  refine ⟨C, hC, fun U => ?_⟩
  let uc := Complex.ofRealCLM.compLp U.val.1
  let v (j : Fin n) := Complex.ofRealCLM.compLp (U.val.2 (fun _ => j))
  have hv (j : Fin n) : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) uc (v j) := by
    apply mapped_weak_derivative Complex.ofRealCLM
    simpa only [List.ofFn_const] using (EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property (fun _ => j)
  obtain ⟨h, _hh, hid, hsplit⟩ := scaled_complex_frequency_split (R := 1) le_rfl uc v hv
  have hf : (highFrequencyLp k (fun j => 𝓕 (v j)) : 𝓢'(Point n, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (highCutoff ξ : ℂ)) (𝓕 (uc : 𝓢'(Point n, ℂ))) :=
    (highFrequency_toTempered k (fun j => 𝓕 (v j))).trans
      (high_frequency_from_derivatives k uc v hv).symm
  have he : h = (𝓕⁻ (highFrequencyLp k (fun j => 𝓕 (v j))) : Lp ℂ 2 (volume : Measure (Point n))) := by
    apply (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
    change (h : 𝓢'(Point n, ℂ)) =
      ((𝓕⁻ (highFrequencyLp k (fun j => 𝓕 (v j))) : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ))
    rw [← Lp.fourierInv_toTemperedDistribution_eq, hf]
    simpa only [scaledCutoff, one_smul] using hid
  have hχ : EAS.HomogeneousInterpolation.frequencyDilate cutoffSchwartz (by norm_num : (0 : ℝ) < 1) = (cutoffSchwartz : 𝓢(Point n, ℂ)) := by
    ext x
    simp only [EAS.HomogeneousInterpolation.frequencyDilate_apply, one_smul]
  rw [hχ, he] at hsplit
  obtain ⟨H, hH, hn⟩ := hnorm (fun j => 𝓕 (v j))
  obtain ⟨L, hL⟩ := schwartz_low_Wtop (m := m) (𝓕⁻ cutoffSchwartz) uc
  refine ⟨L, H, ?_, hL, hn.trans ?_⟩
  · filter_upwards [hsplit, Complex.ofRealCLM.coeFn_compLp U.val.1, hL, hH] with x hx hux hLx hHx
    have hre := congrArg Complex.re (hux.symm.trans hx)
    change baseRepresentative H x = _ at hHx
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.add_re, ← hLx, ← hHx] using hre
  · apply mul_le_mul_of_nonneg_left _ hC
    apply Finset.sum_le_sum
    intro j _
    rw [Lp.norm_fourier_eq]
    simpa [v] using Complex.ofRealCLM.norm_compLp_le (U.val.2 (fun _ => j))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.real_frequency_graph_split_norm
