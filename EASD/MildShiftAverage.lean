import EASD.MildShiftState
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [CompleteSpace F] in
theorem shift_add (a b : Pt n) (u : HeatLp n p F) :
    shiftLp p a (shiftLp p b u) = shiftLp p (a+b) u := by
  apply Lp.ext
  apply (shift_ae a _).trans
  apply (translate_ae a (shift_ae b u)).trans
  apply EventuallyEq.trans _ (shift_ae _ _).symm
  exact Eventually.of_forall fun x => congrArg (fun y => u y) (add_assoc x a b)

theorem shift_average {K : Pt n → ℝ} (hK : Integrable K)
    {u : HeatLp n p F} (hu : TranslationContinuous u) (a : Pt n) :
    (∫ y, K y • shiftLp p (a-y) u) = shiftLp p a (averageShift K 1 u) := by
  have hh := (shiftLp p a).toContinuousLinearMap.integral_comp_comm (shift_integrable hK hu 1)
  apply Eq.trans _ hh
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [one_smul,map_smul,LinearIsometry.coe_toContinuousLinearMap,shift_add,sub_eq_add_neg]

theorem average_mollifier (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
    {u v : HeatLp n p F} (hu : TranslationContinuous u)
    (hv : ⇑v =ᵐ[volume] mollifyVector μ δ u) :
    averageShift (scaled μ δ) 1 u = v := by
  have hi : Integrable (scaled μ δ) := (scaled_contDiff μ (ε := δ)).continuous.integrable_of_hasCompactSupport
    (scaled_hasCompactSupport μ hδ)
  apply test_ext
  intro φ
  rw [averageShift_pair hi hu,testPairing_apply]
  have hh := kernel_test hi φ (Lp.memLp u)
  simp only [one_smul]
  apply hh.symm.trans
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  exact congrArg (fun z : F => φ x • z) hx.symm

end
end EAS.Mild
#print axioms EAS.Mild.shift_add
#print axioms EAS.Mild.shift_average
#print axioms EAS.Mild.average_mollifier