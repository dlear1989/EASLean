import EASD.HeatPairing
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.VectorValued PDE
open scoped ENNReal Convolution
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

def shiftedTest (φ : Test n) (y : Point n) : Test n :=
  ⟨fun x => φ (x+y), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight y), by simp⟩

theorem shift_derivative (α : List (Fin n)) (φ : Test n) (y x : Point n) :
    iteratedPartialDeriv α (shiftedTest φ y).toFun x =
      iteratedPartialDeriv α φ.toFun (x+y) := by
  induction α generalizing x with
  | nil => rfl
  | cons i α ih =>
    simp only [iteratedPartialDeriv, funext ih, partialDeriv, fderiv_comp_add_right]

theorem kernel_test {K : Point n → ℝ} (hK : Integrable K)
    (φ : Test n) {f : Point n → F} (hf : MemLp f p volume) :
    (∫ x, φ x • (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) =
      ∫ y, K y • ∫ x, φ (x+y) • f x := by
  calc
    _ = ∫ x, ∫ y, K y • φ x • f (x-y) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_comm (K _) (φ x),
        integral_smul]
    _ = ∫ y, ∫ x, K y • φ x • f (x-y) :=
      integral_integral_swap (kernel_test_integrable hK φ hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← integral_add_right_eq_self (fun x => K y • φ x • f (x-y)) y]
      simp only [add_sub_cancel_right, integral_smul]

end
end EAS.Mild
#print axioms EAS.Mild.shiftedTest
#print axioms EAS.Mild.shift_derivative
#print axioms EAS.Mild.kernel_test