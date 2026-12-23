import EASD.PenaltyContact
open EAS.MixedSobolev Set Metric PDE
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

theorem penalty_spatial {v : Point n → ℝ} {x : Point n} {δ : ℝ}
    (hv : ContDiffAt ℝ 2 v x)
    (hm : IsLocalMax (fun y => v y - δ * ‖y‖ ^ 2) x) :
    PDE.laplacian v x ≤ δ * (2 * n) ∧
    ∀ z, fderiv ℝ v x z = δ * (2 * ⟪x,z⟫_ℝ) := by
  have hn : ContDiffAt ℝ 2 (fun y : Point n => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : Point n => δ * ‖y‖ ^ 2) x := contDiffAt_const.mul hn
  have hw := hv.sub hg
  have h := hm.laplacian_nonpos hw
  rw [← hw.coordinate_laplacian_eq_laplacian, PDE.laplacian_sub _ _ _ hv hg,
    PDE.laplacian_const_smul, EuclideanLaplacian.laplacian_norm_sq] at h
  refine ⟨sub_nonpos.mp h, fun z => ?_⟩
  have hd := (hv.differentiableAt (by decide)).hasFDerivAt.sub
    (((hasFDerivAt_id x).norm_sq).const_mul δ)
  have he := hd.fderiv.symm.trans hm.fderiv_eq_zero
  have hz := DFunLike.congr_fun (sub_eq_zero.mp he) z
  simpa [two_smul, two_mul, mul_add] using hz

theorem penalty_time {v : ℝ → ℝ} {t η : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hv : DifferentiableAt ℝ v t)
    (hm : IsMaxOn (fun s => v s - η * s) (Icc 0 T) t) :
    η ≤ deriv v t := by
  have h := hv.hasDerivAt.sub ((hasDerivAt_id' t).const_mul η)
  have he := hm.deriv_nonneg_of_left_lt ht htT h.differentiableAt
  change 0 ≤ deriv (v - fun y => η * y) t at he
  rw [h.deriv,mul_one] at he
  exact sub_nonneg.mp he

end
end EAS.Viscous
#print axioms EAS.Viscous.penalty_spatial
#print axioms EAS.Viscous.penalty_time
