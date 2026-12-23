import EASD.HeatSobolevPath
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

def freeDensity (R : DensitySpace n k) (t : ℝ) :=
  if ht : 0 < t then densityHeat n k ht R else R

def freeVelocity (U : VField n k) (t : ℝ) :=
  if ht : 0 < t then velocityHeat n k ht U else U

theorem freeDensity_val (R : DensitySpace n k) (t : ℝ) :
    (freeDensity R t).val = (sobolevPath R.val.1 t, sobolevPath R.val.2 t) := by
  by_cases ht : 0 < t
  · simp only [freeDensity, sobolevPath, dite_eq_left ht]
    rfl
  simp only [freeDensity, sobolevPath, dite_eq_right ht]

theorem freeVelocity_val (U : VField n k) (t : ℝ) :
    (freeVelocity U t).val = (heatPath U.val.1 t, fun a => heatPath (U.val.2 a) t) := by
  by_cases ht : 0 < t
  · simp only [freeVelocity, heatPath, dite_eq_left ht]
    rfl
  simp only [freeVelocity, heatPath, dite_eq_right ht]

theorem freeDensity_continuous (R : DensitySpace n k) : Continuous (freeDensity R) := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def, freeDensity_val]
  exact (sobolevPath_continuous (by norm_num) R.val.1).prodMk
    (sobolevPath_continuous (by norm_num) R.val.2)

theorem freeDensity_norm (R : DensitySpace n k) (t : ℝ) : ‖freeDensity R t‖ ≤ ‖R‖ := by
  change ‖(freeDensity R t).val‖ ≤ ‖R.val‖
  rw [freeDensity_val, Prod.norm_def, Prod.norm_def]
  exact max_le_max (sobolevPath_norm (by norm_num) R.val.1 t)
    (sobolevPath_norm (by norm_num) R.val.2 t)

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
include hk in
theorem velocity_translation (U : VField n k) : TranslationContinuous U.val.1 := by
  obtain ⟨b,hb,_,he⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) U
  exact uniform_translation _ b hb he

include hk in
theorem freeVelocity_continuous (U : VField n k) : Continuous (freeVelocity U) := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def, freeVelocity_val]
  exact (heatPath_continuous (velocity_translation hk U)).prodMk
    (continuous_pi (fun a => heatPath_continuous (finite_translation (by norm_num) (U.val.2 a))))

include hk in
theorem freeVelocity_norm (U : VField n k) (t : ℝ) : ‖freeVelocity U t‖ ≤ ‖U‖ := by
  change ‖(freeVelocity U t).val‖ ≤ ‖U.val‖
  rw [freeVelocity_val, Prod.norm_def, Prod.norm_def]
  apply max_le_max (heatPath_norm (velocity_translation hk U) t)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  exact (heatPath_norm (finite_translation (by norm_num) (U.val.2 a)) t).trans
    (norm_le_pi_norm U.val.2 a)

end
end EAS.Mild
#print axioms EAS.Mild.freeDensity
#print axioms EAS.Mild.freeVelocity
#print axioms EAS.Mild.freeDensity_val
#print axioms EAS.Mild.freeVelocity_val
#print axioms EAS.Mild.freeDensity_continuous
#print axioms EAS.Mild.freeDensity_norm
#print axioms EAS.Mild.velocity_translation
#print axioms EAS.Mild.freeVelocity_continuous
#print axioms EAS.Mild.freeVelocity_norm