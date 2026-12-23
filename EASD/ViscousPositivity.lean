import EASD.PenaltyComparison
import EASD.DensityGradientEquation
open MeasureTheory EAS.HomogeneousEmbedding
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- The continuity equation preserves nonnegativity on the whole space.
Only a lower bound for the divergence is used. -/
theorem density_nonnegative {ε M V K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    {ρ : ℝ → Point n → ℝ} {u : ℝ → Point n → Point n}
    (hc : ContinuousOn (fun p : ℝ × Point n => ρ p.1 p.2) (Icc 0 T ×ˢ univ))
    (hr : ∀ t ∈ Icc 0 T, ∀ x, |ρ t x| ≤ M)
    (hi : ∀ x, 0 ≤ ρ 0 x)
    (hu : ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hq : ∀ t ∈ Ioo 0 T, ∀ x, -K ≤ PDE.divergence (u t) x)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ 2 (ρ t) x ∧
      HasDerivAt (fun s => ρ s x)
        (densityScalarEvolution ε (ρ t) (u t) (PDE.divergence (u t)) x) t) :
    ∀ a ∈ Icc 0 T, ∀ y, 0 ≤ ρ a y := by
  let c := fun t => -Real.exp (-K*t)
  let v := fun t x => c t * ρ t x
  have hc' : Continuous c := by unfold c; fun_prop
  have hv : ContinuousOn (fun p : ℝ × Point n => v p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (hc'.comp continuous_fst).continuousOn.mul hc
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point n) : v t x ≤ M := by
    apply (le_abs_self _).trans
    unfold v c
    rw [abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) ht.1))).trans (hr t ht x)
  have hi' (x : Point n) : v 0 x ≤ 0 := by simpa [v,c] using hi x
  have h : ∀ a ∈ Icc 0 T, ∀ y, v a y ≤ 0 := by
    apply comparison_interior (U := V) le_rfl (le_refl 0) hε hv hb hi'
    intro t ht x hx
    obtain ⟨hs,hd⟩ := hp t ht x
    have hct : HasDerivAt c (-K * c t) t := by
      convert (((hasDerivAt_id' t).const_mul (-K)).exp.neg) using 1
      unfold c
      ring
    have hd' := hct.mul hd
    have hsv : ContDiffAt ℝ 2 (v t) x := contDiffAt_const.mul hs
    refine ⟨hsv,hd'.differentiableAt,fun _ _ => ⟨u t x, hu t ht x, ?_⟩⟩
    have ht' : deriv (fun s => v s x) t = _ := hd'.deriv
    have hl : PDE.laplacian (v t) x = c t * Δ (ρ t) x := by
      rw [← hs.coordinate_laplacian_eq_laplacian]
      exact PDE.laplacian_const_smul _ _ _
    have hf : fderiv ℝ (v t) x = c t • fderiv ℝ (ρ t) x :=
      ((hs.differentiableAt (by decide)).hasFDerivAt.const_mul (c t)).fderiv
    rw [ht',hl,hf,smul_apply, densityScalarEvolution]
    simp only [smul_eq_mul,zero_mul,add_zero]
    have hprod := mul_nonneg (show 0 ≤ K + PDE.divergence (u t) x by linarith [hq t ht x]) hx.le
    unfold v at hprod
    linarith only [hprod]
  intro a ha y
  have hh := h a ha y
  unfold v c at hh
  rw [neg_mul,neg_nonpos] at hh
  exact nonneg_of_mul_nonneg_right hh (Real.exp_pos _)

end
end EAS.Viscous
#print axioms EAS.Viscous.density_nonnegative
