import EAS.AlignmentCbOne
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

theorem split_bound (hd : σ < (d:ℝ)+1) {ρ : X → ℝ} (hi : Integrable ρ)
    (F G : X → X → ℝ) (hf : ∀ x, Integrable (F x))
    (hg : ∀ x, Integrable (G x)) (x y : X) (A B : ℝ)
    (hn : ∀ᵐ z ∂volume, |(F x (x-z) - G x (x-z)) - (F y (y-z) - G y (y-z))| ≤
      A * (ball (0 : X) 1).indicator (fun z => ‖z‖ ^ (-σ)) z)
    (ht : ∀ w, |G x w - G y w| ≤ B * |ρ w|) :
    |(∫ w, F x w) - ∫ w, F y w| ≤ A * SingularConvolution.unitKernelMass d σ +
      B * ∫ w, |ρ w| := by
  let L (a z : X) := F a (a-z) - G a (a-z)
  have hl (a : X) : Integrable (L a) := ((hf a).sub (hg a)).comp_sub_left a
  have he (a : X) : (∫ w, F a w) = (∫ z, L a z) + ∫ w, G a w := by
    have e := integral_sub_left_eq_self (fun w => F a w - G a w) volume a
    rw [integral_sub (hf a) (hg a)] at e
    exact (sub_eq_iff_eq_add.mp e.symm)
  let k := (ball (0 : X) 1).indicator (fun z => ‖z‖ ^ (-σ))
  have hk : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).mpr (origin_kernel_integrableOn hd)
  rw [he x,he y,add_sub_add_comm,← integral_sub (hl x) (hl y),← integral_sub (hg x) (hg y)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := integral_mono_ae ((hl x).sub (hl y)).abs (hk.const_mul A) hn
    rw [integral_const_mul] at h
    simpa only [Pi.sub_apply,k,integral_indicator measurableSet_ball,SingularConvolution.unitKernelMass] using
      abs_integral_le_integral_abs.trans h
  · have h := integral_mono ((hg x).sub (hg y)).abs (hi.abs.const_mul B) ht
    rw [integral_const_mul] at h
    exact abs_integral_le_integral_abs.trans h

end
end EAS.Second
#print axioms EAS.Second.split_bound
