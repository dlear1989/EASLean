import EASD.MildGaussianTime
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open HeatEquation
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompleteSpace X] in
theorem heat_integrable_orbit {f : Pt n → X} (hc : Continuous f)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) (ht : 0 < t) (x : Pt n) :
    Integrable (fun y => fundamentalSolutionHeat y t • f (x-y)) := by
  have hi := fundamentalSolutionHeat_integrable (n := n) t ht
  apply (hi.norm.mul_const M).mono'
  · exact hi.aestronglyMeasurable.smul
      (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem heat_project_orbit {f : Pt n → X} (hc : Continuous f)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) (ht : 0 < t) (x : Pt n) (L : X →L[ℝ] F) :
    L (gaussianFlow t f x) = gaussianFlow t (L ∘ f) x := by
  simp only [gaussianFlow,ite_eq_left ht,convolution_def,ContinuousLinearMap.lsmul_apply]
  rw [← L.integral_comp_comm (heat_integrable_orbit hc hb ht x)]
  simp only [map_smul,Function.comp_apply]

theorem heat_shift_orbit {u : HeatLp n p F} (hu : TranslationContinuous u) (ht : 0 < t) :
    gaussianFlow t (fun a => shiftLp p a u) 0 = heatCLM n p F ht u := by
  have hi := fundamentalSolutionHeat_integrable (n := n) t ht
  have he : gaussianFlow t (fun a => shiftLp p a u) 0 =
      averageShift (fun y => fundamentalSolutionHeat y t) 1 u := by
    simp only [gaussianFlow,ite_eq_left ht,convolution_def,ContinuousLinearMap.lsmul_apply,
      zero_sub,averageShift,one_smul]
  rw [he]
  apply test_ext
  intro φ
  rw [averageShift_pair hi hu,testPairing_apply]
  have hh := integral_congr_ae (ae_eq_rfl (f := (φ : Pt n → ℝ)) |>.smul (heat_ae n p F ht u))
  symm
  apply hh.trans
  simpa only [gaussianFlow,ite_eq_left ht,one_smul] using kernel_test hi φ (Lp.memLp u)

end
end EAS.Mild
#print axioms EAS.Mild.heat_integrable_orbit
#print axioms EAS.Mild.heat_project_orbit
#print axioms EAS.Mild.heat_shift_orbit