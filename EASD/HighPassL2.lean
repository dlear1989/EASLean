import EASD.ScaledParametrix

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A bounded tempered multiplier of modulus at most one acts contractively on L2. -/
theorem bounded_multiplier_L2_contraction {n : ℕ} (a : Point n → ℂ)
    (ha : a.HasTemperateGrowth) (hab : ∀ ξ, ‖a ξ‖ ≤ 1)
    (g : Lp ℂ 2 (volume : Measure (Point n))) :
    ∃ q : Lp ℂ 2 (volume : Measure (Point n)),
      (q : 𝓢'(Point n, ℂ)) = TemperedDistribution.smulLeftCLM ℂ a (g : 𝓢'(Point n, ℂ)) ∧
      ‖q‖ ≤ ‖g‖ := by
  have hm : MemLp a ∞ volume :=
    memLp_top_of_bound ha.1.continuous.aestronglyMeasurable 1 (ae_of_all _ hab)
  let A : Lp ℂ ∞ (volume : Measure (Point n)) := hm.toLp a
  refine ⟨A • g, Lp.toTemperedDistribution_smul_eq ha hm g, ?_⟩
  have he : ‖(A • g : Lp ℂ 2 (volume : Measure (Point n)))‖ ≤ 1 * ‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_lpSMul (r := 2) A g, hm.coeFn_toLp] with ξ hξ hA
    rw [hξ]
    simp only [smul_eq_mul, Pi.mul_apply, norm_mul]
    change A ξ = a ξ at hA
    rw [hA]
    exact mul_le_mul_of_nonneg_right (hab ξ) (norm_nonneg _)
  simpa only [one_mul] using he

theorem scaled_highpass_temperate {n : ℕ} (R : ℝ) :
    (fun ξ : Point n => 1 - (scaledCutoff R ξ : ℂ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const 1).sub
    (Complex.ofRealCLM.hasTemperateGrowth.comp (scaledCutoff_temperate R))

/-- The Fourier high-pass cutoff has modulus at most one, uniformly in radius. -/
theorem scaled_highpass_bound {n : ℕ} (R : ℝ) (ξ : Point n) :
    ‖1 - (scaledCutoff R ξ : ℂ)‖ ≤ 1 := by
  have hc := SobolevSpace.Approximation.radialCutoff_mem_Icc (n := n) 2 (R • ξ)
  change ‖1 - (SobolevSpace.Approximation.radialCutoff 2 (R • ξ) : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc.2)]
  linarith [hc.1]

/-- Filtering an L2 weak derivative costs no scale-dependent constant. -/
theorem scaled_highpass_L2_contraction {n : ℕ} (R : ℝ)
    (g : Lp ℂ 2 (volume : Measure (Point n))) :
    ∃ q : Lp ℂ 2 (volume : Measure (Point n)),
      (q : 𝓢'(Point n, ℂ)) = TemperedDistribution.smulLeftCLM ℂ
        (fun ξ => 1 - (scaledCutoff R ξ : ℂ)) (g : 𝓢'(Point n, ℂ)) ∧
      ‖q‖ ≤ ‖g‖ :=
  bounded_multiplier_L2_contraction _ (scaled_highpass_temperate R)
    (scaled_highpass_bound R) g

/-- Two scalar tempered multipliers commute. -/
theorem tempered_multipliers_commute {n : ℕ} (a b : Point n → ℂ)
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth) (T : 𝓢'(Point n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ a (TemperedDistribution.smulLeftCLM ℂ b T) =
      TemperedDistribution.smulLeftCLM ℂ b (TemperedDistribution.smulLeftCLM ℂ a T) := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hb ha,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply ha hb]
  exact congrArg (fun q : Point n → ℂ => TemperedDistribution.smulLeftCLM ℂ q T)
    (funext fun ξ => mul_comm _ _)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.bounded_multiplier_L2_contraction
#print axioms EAS.HomogeneousEmbedding.scaled_highpass_L2_contraction
#print axioms EAS.HomogeneousEmbedding.tempered_multipliers_commute
