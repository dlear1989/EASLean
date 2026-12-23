import EASD.BoundedDerivatives

open Real MeasureTheory FourierTransform SobolevSpace.Approximation
open scoped ENNReal Convolution SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Homogeneous Sobolev embedding with a bounded zero-order datum: only the pure
order-k weak derivatives are assumed square integrable. The bounded datum itself
need not belong to L². -/
theorem bounded_homogeneous_bounded_regular {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r))
    (u : Lp ℂ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ b : Point n → ℂ, UniformContinuous b ∧ ContDiff ℝ r b ∧ (u : Point n → ℂ) =ᵐ[volume] b ∧
      ∀ j ≤ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ C := by
  let χ : 𝓢(Point n, ℂ) := cutoffSchwartz
  let T : 𝓢'(Point n, ℂ) := u
  let low : Point n → ℂ := (𝓕⁻ χ : 𝓢(Point n, ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] u
  let H : 𝓢'(Point n, ℂ) := 𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ
    (fun ξ => 1 - (highCutoff ξ : ℂ)) (𝓕 T))
  have hH : TemperedDistribution.MemSobolev (k : ℝ) 2 H := high_part_memSobolev k u v hv
  obtain ⟨g, hg, hmom⟩ := PDE.Analysis.Fourier.exists_fourier_memL1_moments_of_memSobolev
    (r := r) (by simpa using hk) hH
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
  have hhigh_smooth : ContDiff ℝ r (high : Point n → ℂ) := by
    dsimp only [high]
    rw [Lp.coe_fourierTransformInv]
    have hfourier : ContDiff ℝ (r : ℕ∞) (𝓕 (g : Point n → ℂ)) :=
      Real.contDiff_fourier fun j hj => hmom j (by exact_mod_cast hj)
    simpa only [Function.comp_def, id_eq, WithTop.coe_natCast,
      ← Real.fourierInv_eq_fourier_neg] using hfourier.comp contDiff_id.neg
  have hlow_smooth : ContDiff ℝ (⊤ : ℕ∞) low := by
    have hw := PDE.integrable_polynomialWeight_smul_of_memLp le_top (Lp.memLp u)
    exact SchwartzMap.contDiff_convolution (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) hw
  refine ⟨fun x => low x + high x,
    hlow.add (EAS.FrequencyDecomposition.inverse_fourier_uniform g),
    (hlow_smooth.of_le (by simp)).add hhigh_smooth, hrep, ?_⟩
  intro j hj
  obtain ⟨C, hC, hlo⟩ := schwartz_convolution_derivatives_bounded j
    (ContinuousLinearMap.mul ℝ ℂ) (𝓕⁻ χ) u
  obtain ⟨D, hD, hhi⟩ := inverse_fourier_derivatives_bounded g hmom j hj
  refine ⟨C + D, add_nonneg hC hD, fun x => ?_⟩
  change ‖iteratedFDeriv ℝ j (low + (high : Point n → ℂ)) x‖ ≤ C + D
  rw [iteratedFDeriv_add (hlow_smooth.of_le (by simp))
    (hhigh_smooth.of_le (by exact_mod_cast hj)), Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hlo x) (hhi x))



/-- The uniform and C^r conclusions of the bounded homogeneous embedding. -/
theorem bounded_homogeneous_regular {n k r : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * ((k : ℝ) - r))
    (u : Lp ℂ ⊤ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ (List.replicate k j) u (v j)) :
    ∃ b : Point n → ℂ, UniformContinuous b ∧ ContDiff ℝ r b ∧
      (u : Point n → ℂ) =ᵐ[volume] b := by
  obtain ⟨b, hb, hbr, hae, _⟩ := bounded_homogeneous_bounded_regular hk u v hv
  exact ⟨b, hb, hbr, hae⟩

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_homogeneous_regular

#print axioms EAS.HomogeneousEmbedding.bounded_homogeneous_bounded_regular
