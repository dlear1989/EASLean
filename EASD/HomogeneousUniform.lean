import EASD.HighFrequencySobolev
import EASD.LowFrequencyPairing
import EASD.FourierUniform
import PDE.Analysis.Fourier.SobolevMoments
import PDE.Analysis.Fourier.L1Reconstruction
import PDE.DistributionTheory.TemperedDistribution.Representative.Uniqueness

open Real MeasureTheory FourierTransform SobolevSpace.Approximation
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The outer cutoff bundled as a complex Schwartz function. -/
def cutoffSchwartz {n : ℕ} : 𝓢(Point n, ℂ) :=
  ((radialCutoff_hasCompactSupport (n := n) (by norm_num : (0 : ℝ) < 2)).toSchwartzMap
    (radialCutoff_contDiff 2)).postcompCLM Complex.ofRealCLM

@[simp] theorem cutoffSchwartz_apply {n : ℕ} (x : Point n) :
    cutoffSchwartz x = (highCutoff x : ℂ) := rfl

/-- Homogeneous Sobolev embedding with a bounded zero-order datum: only the pure
order-k weak derivatives are assumed square integrable. The bounded datum itself
need not belong to L². -/
theorem bounded_homogeneous_uniform {n k : ℕ} [NeZero n] (hk : (n : ℝ) < 2 * k)
    (u : Lp ℂ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ b : Point n → ℂ, UniformContinuous b ∧ (u : Point n → ℂ) =ᵐ[volume] b := by
  let χ : 𝓢(Point n, ℂ) := cutoffSchwartz
  let T : 𝓢'(Point n, ℂ) := u
  let low : Point n → ℂ := (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u
  let H : 𝓢'(Point n, ℂ) := 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ
    (fun ξ => 1 - (highCutoff ξ : ℂ)) (𝓕 T))
  have hH : TemperedDistribution.MemSobolev (k : ℝ) 2 H := high_part_memSobolev k u v hv
  obtain ⟨g, hg, _⟩ := PDE.Analysis.Fourier.exists_fourier_memL1_moments_of_memSobolev
    (r := 0) (by simpa using hk) hH
  let high := Lp.fourierTransformInv g
  have hhigh (φ : 𝓢(Point n, ℂ)) : (∫ x, φ x * high x) = H φ := by
    change (∫ x, φ x • Lp.fourierTransformInv g x) = H φ
    rw [Lp.coe_fourierTransformInv, PDE.Analysis.Fourier.integral_smul_fourierInv_eq,
      ← hg, fourierInv_fourier_eq]
  have hlow : UniformContinuous low := low_part_uniform χ u
  have hsplit : T = 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ χ (𝓕 T)) + H := by
    have hc : (fun ξ : Point n => 1 - (highCutoff ξ : ℂ)) =
        (fun _ : Point n => (1 : ℂ)) - (χ : Point n → ℂ) := rfl
    dsimp only [H]
    rw [hc, TemperedDistribution.smulLeftCLM_sub (by fun_prop) χ.hasTemperateGrowth]
    simp only [sub_apply, TemperedDistribution.smulLeftCLM_const,
      one_smul, fourierInv_sub, fourierInv_fourier_eq]
    abel
  have hlo_bound (x : Point n) : ‖low x‖ ≤
      ‖ContinuousLinearMap.mul ℝ ℂ‖ * (∫ y, ‖(𝓕⁻ χ : 𝓢(Point n, ℂ)) y‖) * ‖u‖ :=
    EAS.FrequencyDecomposition.convolution_bound (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u x
  have hlo_int (φ : 𝓢(Point n, ℂ)) : Integrable (fun x => φ x * low x) := by
    exact φ.integrable.mul_bdd hlow.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x =>
        hlo_bound x)
  have hhi_int (φ : 𝓢(Point n, ℂ)) : Integrable (fun x => φ x * high x) := by
    apply φ.integrable.mul_bdd (c := ∫ y, ‖g y‖) high.continuous.aestronglyMeasurable
    filter_upwards [] with x
    dsimp only [high]
    rw [Lp.fourierTransformInv_apply]
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hrep : (u : Point n → ℂ) =ᵐ[volume] fun x => low x + high x := by
    apply PDE.ae_eq_of_integral_schwartz_smul_eq
      ((Lp.memLp u).locallyIntegrable le_top)
      ((hlow.continuous.add high.continuous).locallyIntegrable)
    intro φ
    simp only [smul_eq_mul, Pi.add_apply, mul_add]
    rw [integral_add (hlo_int φ) (hhi_int φ), hhigh φ,
      ← low_part_pairing χ u φ]
    have hval : T φ = ∫ x, φ x * u x := by
      simp only [T, Lp.toTemperedDistribution_apply, smul_eq_mul]
    rw [← hval]
    exact congrArg (fun S : 𝓢'(Point n, ℂ) => S φ) hsplit
  exact ⟨fun x => low x + high x,
    hlow.add (EAS.FrequencyDecomposition.inverse_fourier_uniform g), hrep⟩

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_homogeneous_uniform
