import EASD.LifeShiftForce
import EASD.MildDerivativePath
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

def nearMass (n : ℕ) (σ : ℝ) := ∫ z : Pt n, nearKernel σ z

def EulerPath.aRate (M t : ℝ) :=
  2*(σ+1)*((c.P t*nearMass n σ + n*c.J t)*c.G t +
    (M*nearMass n σ + ‖massClass Z.1‖)*c.H t)

include hk hs hd
theorem EulerPath.force_gap (hp : NonnegativeData Z) {M : ℝ}
    (hr : ∀ x, |c.R t x| ≤ M) (z x y : Pt n) :
    ‖shiftGap (physicalAlignment σ (c.R t) (c.V t)) z x -
      shiftGap (physicalAlignment σ (c.R t) (c.V t)) z y‖ ≤
      c.aRate M t * ‖z‖ * ‖x-y‖ := by
  let a := projIcc 0 T c.positive.le t
  have hm := density_L1_representative _ _ (c.density a)
  have hi : Integrable (c.R t) := hm.1
  have hm' : (∫ x, |c.R t x|) = ‖massClass Z.1‖ :=
    hm.2.trans (c.propagate hk hs hd hp a).2.1
  have hv : ∀ x, ‖c.V t x‖ ≤ ‖Z.2.val.1‖ := (c.basic_bounds hk hs hd hp _ a.property).2
  have hj : Integrable (translateField (c.R t) z) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hi
  have hu : LipschitzWith ⟨c.G t,(c.jet_pos hk t).1⟩ (translateField (c.V t) z) := by
    apply LipschitzWith.of_dist_le_mul
    intro w q
    simpa only [translateField,dist_add_right] using (c.V_lip hk t).dist_le_mul (w+z) (q+z)
  have he (r) : shiftGap (physicalAlignment σ (c.R t) (c.V t)) z r =
      physicalAlignment σ (shiftGap (c.R t) z) (translateField (c.V t) z) r +
      physicalAlignment σ (c.R t) (shiftGap (c.V t) z) r := by
    unfold shiftGap
    rw [← translate_force]
    exact alignment_split hs hd hj hi (fun w => hr (w+z)) hr hu.continuous
      (c.V_lip hk t).continuous (fun w => hv (w+z)) hv r
  have hg (w) : |shiftGap (c.R t) z w| ≤ c.P t * ‖z‖ := by
    have hh := (c.R_lip hk t).dist_le_mul (w+z) w
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hh
    exact hh
  have ha := alignment_first hs hd (gap_int hi z) hg hu (fun w => hv (w+z)) x y
  have hb := alignment_first hs hd hi hr (c.gap_lip hk z t) (c.gap_speed hk z t) x y
  rw [he x,he y,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  change 2*(σ+1)*kernelSize σ (c.P t * ‖z‖) (shiftGap (c.R t) z)*c.G t*‖x-y‖ +
      2*(σ+1)*kernelSize σ M (c.R t)*(c.H t*‖z‖)*‖x-y‖ ≤ _
  unfold kernelSize EulerPath.aRate nearMass
  rw [hm']
  have hG := (c.jet_pos hk t).1
  have hh := mul_le_mul_of_nonneg_right (c.shift_gap z t)
    (show 0 ≤ 2*(σ+1)*c.G t*‖x-y‖ by positivity)
  linarith only [hh]

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.force_gap

