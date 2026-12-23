import EASD.ScaledHighFrequency
open MeasureTheory FourierTransform SobolevSpace.Approximation
open scoped ENNReal SchwartzMap
namespace EAS.HomogeneousEmbedding
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Fit the support of a radial auxiliary cutoff strictly inside the
plateau of an arbitrary (possibly complex, nonradial) Schwartz multiplier. -/
theorem fit_cutoff (χ : 𝓢(Point n, ℂ)) {r : ℝ} (hr : 0 < r)
    (hc : ∀ ξ, ‖ξ‖ < r → χ ξ = 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ξ, (1 - χ ξ) * (1 - (scaledCutoff R ξ : ℂ)) = 1 - χ ξ := by
  let R := 1 + 4/r
  have hp : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have he : 4 < R*r := by
    unfold R
    rw [add_mul,div_mul_cancel₀ _ hr.ne']
    linarith
  refine ⟨R,hp,fun ξ => ?_⟩
  by_cases h : scaledCutoff R ξ = 0
  · simp [h]
  have hb := tsupport_radialCutoff_subset (n := n) (by norm_num : (0:ℝ) < 2)
    (subset_tsupport (radialCutoff 2) (show radialCutoff 2 (R • ξ) ≠ 0 from h))
  have hR : 0 < R := zero_lt_one.trans_le hp
  have hξ : R*‖ξ‖ ≤ 4 := by
    simp only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hR.le] at hb
    linarith
  rw [hc ξ (lt_of_mul_lt_mul_left (hξ.trans_lt he) hR.le)]
  simp

/-- Bounded, temperate weighted coefficients reconstruct the high frequencies
directly from the pure top derivatives. -/
theorem arbitrary_symbols (χ : 𝓢(Point n, ℂ)) {r : ℝ} (hr : 0 < r)
    (hc : ∀ ξ, ‖ξ‖ < r → χ ξ = 1) (k : ℕ) :
    ∃ (B : ℝ) (c : Fin n → Point n → ℂ), 0 ≤ B ∧
      (∀ j, (c j).HasTemperateGrowth) ∧
      (∀ j ξ, ‖(besselWeight k ξ : ℂ) * c j ξ‖ ≤ B) ∧
      ∀ T : 𝓢'(Point n, ℂ),
        TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - χ ξ) T =
          ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (c j)
            (TemperedDistribution.smulLeftCLM ℂ (pureSymbol k j) T) := by
  obtain ⟨R,hR,he⟩ := fit_cutoff χ hr hc
  obtain ⟨B,hB,hb⟩ := scaled_weighted_coefficient_bound (n:=n) hR k
  let a := fun ξ => 1 - χ ξ
  have ha : a.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub χ.hasTemperateGrowth
  let c (j : Fin n) (ξ : Point n) := scaledCoefficient R k j ξ * a ξ
  refine ⟨B*(1+‖χ.toBoundedContinuousFunction‖),c,by positivity,
    fun j => (scaledCoefficient_temperate R k j).mul ha,?_,?_⟩
  · intro j ξ
    unfold c
    rw [← mul_assoc,norm_mul]
    apply mul_le_mul (hb j ξ) _ (norm_nonneg _) hB
    exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl (χ.toBoundedContinuousFunction.norm_coe_le_norm ξ))
  · intro T
    have ht : (fun ξ : Point n => 1 - (scaledCutoff R ξ : ℂ)).HasTemperateGrowth := (Function.HasTemperateGrowth.const (1:ℂ)).sub
      (Complex.ofRealCLM.hasTemperateGrowth.comp (scaledCutoff_temperate (n:=n) R))
    calc
      _ = TemperedDistribution.smulLeftCLM ℂ a
          (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ)) T) := by
        rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply ht ha]
        exact congrArg (fun f : Point n → ℂ => TemperedDistribution.smulLeftCLM ℂ f T)
          (funext fun ξ => (by change 1 - χ ξ = (1 - (scaledCutoff R ξ : ℂ)) * (1 - χ ξ); rw [mul_comm,he]))
      _ = _ := by
        rw [scaled_reconstruct_tempered R k, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (scaledCoefficient_temperate R k j) ha]
        rfl

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.arbitrary_symbols

