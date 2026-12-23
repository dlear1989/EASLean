import EASD.ScaledHighFrequency
import EASD.FourierLowPassScaling

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Convolution SchwartzMap Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual high-pass Hk representative at each radius, with the physical
low convolution as its exact almost-everywhere complement. -/
theorem scaled_complex_frequency_split {n k : ℕ} [NeZero n]
    {R : ℝ} (hR : 1 ≤ R)
    (u : Lp ℂ ∞ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ h : Lp ℂ 2 (volume : Measure (Point n)),
      TemperedDistribution.MemSobolev (k : ℝ) 2 (h : 𝓢'(Point n, ℂ)) ∧
      (h : 𝓢'(Point n, ℂ)) =
        𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ))
          (𝓕 (u : 𝓢'(Point n, ℂ)))) ∧
      (u : Point n → ℂ) =ᵐ[volume] fun x =>
        ((𝓕⁻ (EAS.HomogeneousInterpolation.frequencyDilate cutoffSchwartz (zero_lt_one.trans_le hR)) : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x + h x := by
  let χ : 𝓢(Point n, ℂ) := (EAS.HomogeneousInterpolation.frequencyDilate cutoffSchwartz (zero_lt_one.trans_le hR))
  let low : Point n → ℂ := (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u
  have hχ : (χ : Point n → ℂ) = fun ξ => (scaledCutoff R ξ : ℂ) := by
    funext ξ
    simp only [χ, EAS.HomogeneousInterpolation.frequencyDilate_apply,
      cutoffSchwartz_apply, scaledCutoff]
  obtain ⟨G, hG, hGmem⟩ := scaled_high_part_memSobolev hR k u v hv
  let h : Lp ℂ 2 (volume : Measure (Point n)) := 𝓕⁻ G
  have hH : TemperedDistribution.MemSobolev (k : ℝ) 2 (h : 𝓢'(Point n, ℂ)) := by
    change TemperedDistribution.MemSobolev (k : ℝ) 2 ((𝓕⁻ G : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ))
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact hGmem
  have hid : (h : 𝓢'(Point n, ℂ)) =
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ) (𝓕 (u : 𝓢'(Point n, ℂ)))) := by
    change ((𝓕⁻ G : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ)) = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    congr 1
    rw [hχ]
    exact hG.symm
  have hsplit : (u : 𝓢'(Point n, ℂ)) =
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ χ (𝓕 (u : 𝓢'(Point n, ℂ)))) + (h : 𝓢'(Point n, ℂ)) := by
    rw [hid]
    exact cutoff_distribution_split χ _
  have hlo : UniformContinuous low := low_part_uniform χ u
  have hlo_int (φ : 𝓢(Point n, ℂ)) : Integrable (fun x => φ x * low x) := by
    exact φ.integrable.mul_bdd hlo.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x =>
        EAS.FrequencyDecomposition.convolution_bound (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u x)
  have hhi_int (φ : 𝓢(Point n, ℂ)) : Integrable (fun x => φ x * h x) :=
    (φ.memLp 2 volume).integrable_mul (Lp.memLp h)
  refine ⟨h, hH, ?_, ?_⟩
  · simpa only [hχ] using hid
  apply PDE.ae_eq_of_integral_schwartz_smul_eq
    ((Lp.memLp u).locallyIntegrable le_top)
    (hlo.continuous.locallyIntegrable.add ((Lp.memLp h).locallyIntegrable (by norm_num)))
  intro φ
  simp only [smul_eq_mul, Pi.add_apply, mul_add]
  rw [integral_add (hlo_int φ) (hhi_int φ), ← low_part_pairing χ u φ]
  have hval (f : Lp ℂ 2 (volume : Measure (Point n))) :
      (f : 𝓢'(Point n, ℂ)) φ = ∫ x, φ x * f x := by
    simp only [Lp.toTemperedDistribution_apply, smul_eq_mul]
  rw [← hval h]
  have huval : (u : 𝓢'(Point n, ℂ)) φ = ∫ x, φ x * u x := by
    simp only [Lp.toTemperedDistribution_apply, smul_eq_mul]
  rw [← huval]
  exact congrArg (fun T : 𝓢'(Point n, ℂ) => T φ) hsplit


/-- The real high-pass approximant is an actual Hk graph. Its complement is
the expanding low-pass kernel applied to the original bounded real datum. -/
theorem scaled_real_frequency_graph_split {n k : ℕ} [NeZero n]
    {R : ℝ} (hR : 1 ≤ R)
    (u : Lp ℝ ∞ (volume : Measure (Point n)))
    (v : Fin n → Lp ℝ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ H : W^{k,2}(ℝ^n),
      (u : Point n → ℝ) =ᵐ[volume] fun x =>
        ((EAS.HomogeneousInterpolation.lowPassKernel
          ((𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM) R)
            ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x + baseRepresentative H x := by
  let uc := Complex.ofRealCLM.compLp u
  obtain ⟨h, hh, _, hsplit⟩ := scaled_complex_frequency_split hR uc
    (fun j => Complex.ofRealCLM.compLp (v j))
    (fun j => mapped_weak_derivative Complex.ofRealCLM _ _ _ (hv j))
  obtain ⟨H, hH⟩ := Fractional.exists_wkpSpaceOn_re_of_memSobolev h hh
  refine ⟨H, ?_⟩
  have he := EAS.HomogeneousInterpolation.scaled_low_convolution_real cutoffSchwartz u
    (zero_lt_one.trans_le hR)
  filter_upwards [hsplit, Complex.ofRealCLM.coeFn_compLp u, hH] with x hx hux hHx
  change baseRepresentative H x = (h x).re at hHx
  have hre := congrArg Complex.re (hux.symm.trans hx)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.add_re, ← hHx] at hre
  rw [← congrFun he x]
  exact hre

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.scaled_complex_frequency_split
#print axioms EAS.HomogeneousEmbedding.scaled_real_frequency_graph_split
