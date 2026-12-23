import EASD.LifeHInc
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

variable {M : ℝ} (hp : NonnegativeData Z) (hM : 0 ≤ M)
    (hr : ∀ t ∈ Icc (0:ℝ) T, ∀ x, |c.rho t x| ≤ M)
include hk hs hd hp hM hr

theorem EulerPath.jet_increment (j : t ∈ Icc (0:ℝ) T) (z x : Pt n) :
    ‖c.uJet t (x+z) - c.uJet t x‖ ≤ (c.H 0 + accum (c.hRate M) t)*‖z‖ := by
  let V := ‖Z.2.val.1‖
  have hv (r) (i : r ∈ Icc (0:ℝ) T) (y) : ‖c.vel r y‖ ≤ V :=
    (c.basic_bounds hk hs hd hp r i).2 y
  have hc : Continuous (incSpace c.vel z).uncurry :=
    (c.uc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub c.uc
  have hz : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr c.positive.le
  have hi (y w) : ‖incSpace c.vel z 0 y - incSpace c.vel z 0 w‖ ≤ c.H 0*‖z‖*‖y-w‖ := by
    have hl := (c.gap_lip hk z 0).dist_le_mul y w
    unfold EulerPath.V at hl
    rw [pin_eq c.positive.le hz,dist_eq_norm,dist_eq_norm] at hl
    exact hl
  have ht (r) (i : r ∈ Ioo (0:ℝ) T) (y) :=
    (c.equations.velocity r (Ioo_subset_Icc_self i) y).hasDerivAt (Icc_mem_nhds i.1 i.2)
  have he := variable_gradient (f:=incSpace c.vel z) (D:=incSpace (velRate σ c.rho c.vel) z)
    (u:=c.vel) (U:=V+V) (B:=c.H 0*‖z‖) (C:=fun r => c.hRate M r * ‖z‖)
    (mul_nonneg (c.jet_pos hk 0).2 (norm_nonneg _))
    (fun r => mul_nonneg (c.hRate_pos hk hs hM r) (norm_nonneg _))
    ((c.hRate_cont hk M).mul continuous_const) hc
    (fun r i y => (norm_sub_le _ _).trans (add_le_add (hv r i _) (hv r i _))) hi
    (fun r i y => (hv r (Ioo_subset_Icc_self i) y).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
    (fun r _ y => (inc_fderiv z ((c.spaceV r).differentiable (by norm_num)) y).differentiableAt)
    (fun r i y => (ht r i (y+z)).sub (ht r i y))
    (fun r i => c.double_inc hk hs hd hp (Ioo_subset_Icc_self i)
      (hr r (Ioo_subset_Icc_self i)) z) t j x
  rw [(inc_fderiv z ((c.spaceV t).differentiable (by norm_num)) x).fderiv] at he
  unfold EulerPath.uJet accum
  rw [pin_eq c.positive.le j,add_mul]
  unfold accum at he
  rw [intervalIntegral.integral_mul_const] at he
  exact he

theorem EulerPath.H_estimate (j : t ∈ Icc (0:ℝ) T) :
    c.H t ≤ c.H 0 + accum (c.hRate M) t := by
  let K : ℝ≥0 := ⟨_,add_nonneg (c.jet_pos hk 0).2 (accum_pos (c.hRate_pos hk hs hM) j.1)⟩
  have hl : LipschitzWith K (c.uJet t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    have he := c.jet_increment hk hs hd hp hM hr j (x-y) y
    rw [add_sub_cancel] at he
    exact he
  exact supSize_le fun _ => norm_fderiv_le_of_lipschitz ℝ hl

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.jet_increment
#print axioms EAS.Mild.EulerPath.H_estimate

