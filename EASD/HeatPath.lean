import EASD.HeatScale
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.GraphSpace.Rellich
open scoped ENNReal Convolution Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

variable [CompleteSpace F]

def heatPath (u : HeatLp n p F) (t : ℝ) :=
  if ht : 0 < t then heatCLM n p F ht u else u

omit [CompleteSpace F] in
theorem heatPath_ae (u : HeatLp n p F) (t : ℝ) :
    ⇑(heatPath u t) =ᵐ[volume] gaussianFlow t u := by
  by_cases ht : 0 < t
  · rw [heatPath, dite_eq_left ht]
    exact heat_ae n p F ht u
  rw [heatPath,dite_eq_right ht,gaussianFlow_of_nonpos (not_lt.mp ht)]

theorem heatPath_average {u : HeatLp n p F} (hu : TranslationContinuous u) (t : ℝ) :
    heatPath u t = averageShift (fun y => fundamentalSolutionHeat y 1) (Real.sqrt t) u := by
  by_cases ht : 0 < t
  · rw [heatPath, dite_eq_left ht, heat_as_average ht hu]
  rw [heatPath, dite_eq_right ht, Real.sqrt_eq_zero_of_nonpos (not_lt.mp ht)]
  simp only [averageShift, zero_smul, neg_zero, shift_zero, integral_smul_const,
    fundamentalSolutionHeat_integral 1 one_pos, one_smul]

theorem heatPath_continuous {u : HeatLp n p F} (hu : TranslationContinuous u) :
    Continuous (heatPath u) := by
  simp_rw [funext (heatPath_average hu)]
  exact (averageShift_continuous (fundamentalSolutionHeat_integrable 1 one_pos) hu).comp
    Real.continuous_sqrt

theorem heatPath_norm {u : HeatLp n p F} (hu : TranslationContinuous u) (t : ℝ) :
    ‖heatPath u t‖ ≤ ‖u‖ := by
  rw [heatPath_average hu, averageShift]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs,
    abs_of_pos (fundamentalSolutionHeat_pos _ 1 one_pos), integral_mul_const,
    fundamentalSolutionHeat_integral 1 one_pos, one_mul, le_refl]

omit [CompleteSpace F] in
theorem heatPath_zero (u : HeatLp n p F) : heatPath u 0 = u := by simp [heatPath]

end
end EAS.Mild
#print axioms EAS.Mild.heatPath
#print axioms EAS.Mild.heatPath_ae
#print axioms EAS.Mild.heatPath_average
#print axioms EAS.Mild.heatPath_continuous
#print axioms EAS.Mild.heatPath_norm
#print axioms EAS.Mild.heatPath_zero