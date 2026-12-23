import EASD.SchwartzLowGraph
import EASD.HomogeneousUniformBridge
import PDE.Spaces.Sobolev.Fractional.Integer.RealPart.AllOrder

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Convolution SchwartzMap Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Low/high Fourier splitting as an identity of distributions. -/
theorem cutoff_distribution_split {n : ℕ} (χ : 𝓢(Point n, ℂ)) (T : 𝓢'(Point n, ℂ)) :
    T = 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ χ (𝓕 T)) +
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ) (𝓕 T)) := by
  have hc : (fun ξ : Point n => 1 - χ ξ) = (fun _ : Point n => (1 : ℂ)) - (χ : Point n → ℂ) := rfl
  rw [hc, TemperedDistribution.smulLeftCLM_sub (by fun_prop) χ.hasTemperateGrowth]
  simp only [sub_apply, TemperedDistribution.smulLeftCLM_const, one_smul,
    fourierInv_sub, fourierInv_fourier_eq]
  abel

/-- The actual high part has an L² representative of order k and the original
bounded datum is the sum of this representative and its physical low convolution. -/
theorem complex_frequency_split {n k : ℕ} [NeZero n]
    (u : Lp ℂ ∞ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ h : Lp ℂ 2 (volume : Measure (Point n)),
      TemperedDistribution.MemSobolev (k : ℝ) 2 (h : 𝓢'(Point n, ℂ)) ∧
      (u : Point n → ℂ) =ᵐ[volume] fun x =>
        ((𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u) x + h x := by
  let χ : 𝓢(Point n, ℂ) := cutoffSchwartz
  let low : Point n → ℂ := (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u
  let G := highFrequencyLp k (fun j => 𝓕 (v j))
  let h : Lp ℂ 2 (volume : Measure (Point n)) := 𝓕⁻ G
  have hH : TemperedDistribution.MemSobolev (k : ℝ) 2 (h : 𝓢'(Point n, ℂ)) := by
    change TemperedDistribution.MemSobolev (k : ℝ) 2 ((𝓕⁻ G : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ))
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact highFrequency_memSobolev k (fun j => 𝓕 (v j))
  have hid : (h : 𝓢'(Point n, ℂ)) =
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ) (𝓕 (u : 𝓢'(Point n, ℂ)))) := by
    change ((𝓕⁻ G : Lp ℂ 2 volume) : 𝓢'(Point n, ℂ)) = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    congr 1
    exact (highFrequency_toTempered k (fun j => 𝓕 (v j))).trans
      (high_frequency_from_derivatives k u v hv).symm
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
  refine ⟨h, hH, ?_⟩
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

/-- The bounded homogeneous REAL datum splits into a low W^{m,infinity} graph
and a high H^k graph. The original datum itself is never assumed to lie in L². -/
theorem real_frequency_graph_split {n k m : ℕ} [NeZero n]
    (u : Lp ℝ ∞ (volume : Measure (Point n)))
    (v : Fin n → Lp ℝ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ L : W^{m,∞}(ℝ^n), ∃ H : W^{k,2}(ℝ^n),
      (u : Point n → ℝ) =ᵐ[volume] fun x => baseRepresentative L x + baseRepresentative H x := by
  let uc := Complex.ofRealCLM.compLp u
  obtain ⟨h, hh, hsplit⟩ := complex_frequency_split uc
    (fun j => Complex.ofRealCLM.compLp (v j))
    (fun j => mapped_weak_derivative Complex.ofRealCLM _ _ _ (hv j))
  obtain ⟨H, hH⟩ := Fractional.exists_wkpSpaceOn_re_of_memSobolev h hh
  obtain ⟨L, hL⟩ := schwartz_low_Wtop (m := m) (𝓕⁻ cutoffSchwartz) uc
  refine ⟨L, H, ?_⟩
  filter_upwards [hsplit, Complex.ofRealCLM.coeFn_compLp u, hL, hH] with x hx hux hLx hHx
  change baseRepresentative H x = (h x).re at hHx
  have hre := congrArg Complex.re (hux.symm.trans hx)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.add_re, ← hLx, ← hHx] using hre

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.cutoff_distribution_split
#print axioms EAS.HomogeneousEmbedding.complex_frequency_split
#print axioms EAS.HomogeneousEmbedding.real_frequency_graph_split
