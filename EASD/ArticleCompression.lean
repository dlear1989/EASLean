import EASD.MaximalConservation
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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

open Metric
variable {r : OriginSpace d → ℝ} {v : OriginSpace d → OriginSpace d}
include hk hs hd
theorem InitialFields.origin_integrable (a : InitialFields Z r v) :
    Integrable (fun y => ‖y‖ ^ (-σ) * r y) := by
  obtain ⟨U,⟨b⟩⟩ := lifetimes_nonempty hk hs hd a.data
  have j := left_mem_Icc.mpr b.positive.le
  obtain ⟨M,_,hb⟩ := b.rho_bounds hk
  have e := (life_fields_eq hk hs hd b j).1.symm.trans (a.initial_eq hk hs hd).1
  have hr (y) : |r y| ≤ M := by rw [← e]; exact (hb 0 j y).1
  have hi := (density_L1_representative _ _ a.density).1
  have hm := ((nearKernel_integrable hd).const_mul M).add hi.abs
  apply hm.mono'
  · exact ((measurable_id.norm.pow_const (-σ)).mul a.rc.measurable).aestronglyMeasurable
  filter_upwards with y
  have hp := Real.rpow_nonneg (norm_nonneg y) (-σ)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  change _ ≤ M * nearKernel σ y + |r y|
  unfold nearKernel
  by_cases h : y ∈ ball (0 : OriginSpace d) 1
  · rw [indicator_of_mem h]
    exact (mul_le_mul_of_nonneg_left (hr y) hp).trans
      (by rw [mul_comm]; exact le_add_of_nonneg_right (abs_nonneg _))
  · rw [indicator_of_notMem h,mul_zero,zero_add]
    have hz : 1 ≤ ‖y‖ := by simpa [mem_ball,dist_zero_right] using h
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hz (neg_nonpos.mpr hs.le))

omit hk hs hd in
theorem InitialFields.longitudinal_negative (a : InitialFields Z r v)
    (hn : compressionAt σ r v < 0) :
    (fderiv ℝ v 0 (EuclideanSpace.single (0 : Fin (d+1)) 1)) 0 < 0 := by
  have h : 0 ≤ originConvolution σ r :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (a.sign x)
  exact lt_of_le_of_lt (le_add_of_nonneg_right h) hn

end
end EAS.Mild
#print axioms EAS.Mild.InitialFields.origin_integrable
#print axioms EAS.Mild.InitialFields.longitudinal_negative

