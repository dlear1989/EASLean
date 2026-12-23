import EASD.HeatTranslation
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.GraphSpace.Rellich
open scoped ENNReal Convolution Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

variable [CompleteSpace F]

theorem test_ext {u v : HeatLp n p F} (h : ∀ φ : Test n, testPairing p φ u = testPairing p φ v) :
    u = v := by
  have hw : SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤ [] u v := by
    refine ⟨((Lp.memLp u).locallyIntegrable Fact.out).locallyIntegrableOn _,
      ((Lp.memLp v).locallyIntegrable Fact.out).locallyIntegrableOn _, ?_⟩
    intro φ
    simpa [SobolevSpace.domainMeasure, PDE.iteratedPartialDeriv, testPairing_apply] using h φ
  apply Lp.ext
  simpa [SobolevSpace.domainMeasure] using
    (SobolevSpace.VectorValued.hasWeakDerivativeOn_nil hw.locallyIntegrable_f).ae_eq hw

theorem averageShift_pair {K : Point n → ℝ} (hK : Integrable K)
    {u : HeatLp n p F} (hu : TranslationContinuous u) (a : ℝ) (φ : Test n) :
    testPairing p φ (averageShift K a u) =
      ∫ y, K y • ∫ x, φ (x+a • y) • u x := by
  unfold averageShift
  rw [← (testPairing p φ).integral_comp_comm (shift_integrable hK hu a)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [map_smul, testPairing_apply, shiftLp_pair]
  simp only [sub_neg_eq_add]

omit [CompleteSpace F] in
theorem heat_scaled_integral {a : ℝ} (ha : 0 < a) (g : Point n → F) :
    (∫ y, fundamentalSolutionHeat y (a^2) • g y) =
      ∫ y, fundamentalSolutionHeat y 1 • g (a • y) := by
  have hd := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Point n)))
    (fun y => fundamentalSolutionHeat y (a^2) • g y) a (hR := ha.le)
  have he (y : Point n) : fundamentalSolutionHeat (a • y) (a^2) =
      (a^n)⁻¹ * fundamentalSolutionHeat y 1 := by
    simpa only [mul_one, Real.rpow_neg ha.le, Real.rpow_natCast] using
      fundamentalSolutionHeat_scaling y 1 a one_pos ha
  simp_rw [he, mul_smul, integral_smul, finrank_euclideanSpace_fin] at hd
  exact (smul_right_injective F (inv_ne_zero (pow_ne_zero n ha.ne')) hd).symm

theorem heat_as_average (ht : 0 < t) {u : HeatLp n p F} (hu : TranslationContinuous u) :
    heatCLM n p F ht u = averageShift (fun y => fundamentalSolutionHeat y 1) (Real.sqrt t) u := by
  apply test_ext
  intro φ
  rw [averageShift_pair (fundamentalSolutionHeat_integrable 1 one_pos) hu, testPairing_apply]
  have he := integral_congr_ae (ae_eq_rfl (f := (φ : Point n → ℝ)) |>.smul (heat_ae n p F ht u))
  refine he.trans ?_
  simp only [gaussianFlow, ht, ite_true]
  rw [kernel_test (fundamentalSolutionHeat_integrable t ht) φ (Lp.memLp u)]
  simpa only [Real.sq_sqrt ht.le] using heat_scaled_integral (Real.sqrt_pos.mpr ht)
    (fun y => ∫ x, φ (x+y) • u x)

end
end EAS.Mild
#print axioms EAS.Mild.test_ext
#print axioms EAS.Mild.averageShift_pair
#print axioms EAS.Mild.heat_scaled_integral
#print axioms EAS.Mild.heat_as_average