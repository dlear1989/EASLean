import EASD.StrongExistence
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

variable {σ M V : ℝ} {u : Pt n → Pt n} {ρ : Pt n → ℝ}

theorem power_gap {a b : ℝ} (hs : 0 < σ) (ha : 0 < a) (hab : a ≤ b) :
    |a ^ (-σ) - b ^ (-σ)| * a ≤ σ * a ^ (-σ) * (b-a) := by
  let f := fun t : ℝ => t ^ (-σ)
  let d := fun t : ℝ => -σ * t^(-σ-1)
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt f (d t) (Icc a b) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht.1).ne')).hasDerivWithinAt
  have hb (t) (ht : t ∈ Icc a b) : ‖d t‖ ≤ σ * a^(-σ-1) := by
    unfold d
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hs,abs_of_pos
      (Real.rpow_pos_of_pos (ha.trans_le ht.1) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) hs.le
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr hab)] at h
  apply (mul_le_mul_of_nonneg_right h ha.le).trans
  rw [Real.rpow_sub_one ha.ne']
  exact le_of_eq (by field_simp)

theorem power_gap_dist (hs : 0 < σ) {x z y : Pt n} (hx : x ≠ y)
    (h : ‖x-y‖ ≤ ‖z-y‖) :
    |‖x-y‖ ^ (-σ) - ‖z-y‖ ^ (-σ)| * ‖x-y‖ ≤ σ * ‖x-y‖ ^ (-σ) * ‖x-z‖ := by
  apply (power_gap hs (norm_sub_pos_iff.mpr hx) h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := norm_sub_norm_le (z-y) (x-y)
  rwa [sub_sub_sub_cancel_right,norm_sub_rev z x] at hh

end
end EAS.Mild
#print axioms EAS.Mild.power_gap
#print axioms EAS.Mild.power_gap_dist

