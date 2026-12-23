import SecondKernel
import SecondSplit
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

theorem convolution_bound {ρ : X → ℝ} (hs : 0 ≤ σ) (hd : σ < (d:ℝ)+1)
    (hi : Integrable ρ) (hm : ∀ a, |ρ a| ≤ M) (hr : LipschitzWith R ρ) (x y : X) :
    |SingularConvolution.convolution σ ρ x - SingularConvolution.convolution σ ρ y| ≤
      ((R:ℝ)*SingularConvolution.unitKernelMass d σ + σ*(∫ w, |ρ w|))*‖x-y‖ := by
  let G (a w : X) := tail σ (a-w)*ρ w
  have hg (a : X) : Integrable (G a) := by
    apply hi.bdd_mul (c:=1)
    · unfold tail cap
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact tail_le hs _
  refine (split_bound hd hi (fun a w => ‖a-w‖ ^ (-σ)*ρ w) G
    (SingularConvolution.integrable_kernel_density hs hd hi hm) hg x y
    ((R:ℝ)*‖x-y‖) (σ*‖x-y‖) ?_ ?_).trans (le_of_eq (by ring))
  · filter_upwards [volume.ae_ne (0 : X)] with z h0
    dsimp only [G,tail]
    rw [sub_sub_self,sub_sub_self,← sub_mul,← sub_mul,← mul_sub]
    by_cases hz : z ∈ ball (0 : X) 1
    · rw [indicator_of_mem hz]
      have hn := norm_pos_iff.mpr h0
      have ha := Real.rpow_le_rpow_of_nonpos hn (show ‖z‖ ≤ cap z from le_max_left _ _)
        (neg_nonpos.mpr hs)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha),mul_comm]
      exact mul_le_mul (by simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,sub_sub_sub_cancel_right]
        using hr.dist_le_mul (x-z) (y-z))
        (sub_le_self _ (Real.rpow_nonneg (cap_pos z).le _)) (sub_nonneg.mpr ha) (by positivity)
    · rw [indicator_of_notMem hz,show cap z = ‖z‖ from max_eq_left (by simpa [mem_ball] using hz)]
      simp
  · intro w
    dsimp only [G]
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [sub_sub_sub_cancel_right] using tail_sub hs (x-w) (y-w)) (abs_nonneg _)

end
end EAS.Second
#print axioms EAS.Second.convolution_bound

