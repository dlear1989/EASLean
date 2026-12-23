import EASD.DensityCutoffError
import PDE.Analysis.Calculus.LocalExtrema
import PDE.Analysis.Calculus.Laplacian.Extrema
import PDE.FDeriv.Euclidean.Laplacian

open EAS.MixedSobolev Set Metric PDE
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

set_option maxHeartbeats 800000 in
/-- Quadratic penalization gives a global contact on the closed time slab. -/
theorem penalty_contact {w : ℝ → Point n → ℝ} {M δ : ℝ}
    (hT : 0 ≤ T) (hd : 0 < δ)
    (hc : ContinuousOn (fun p : ℝ × Point n => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ M) :
    ∃ t ∈ Icc 0 T, ∃ x, ∀ s ∈ Icc 0 T, ∀ y,
      w s y - δ * ‖y‖ ^ 2 ≤ w t x - δ * ‖x‖ ^ 2 := by
  let R := Real.sqrt ((M - w 0 0) / δ)
  let K := Icc 0 T ×ˢ closedBall (0 : Point n) R
  have hz : ((0 : ℝ), (0 : Point n)) ∈ K :=
    ⟨⟨le_rfl,hT⟩, mem_closedBall_self (Real.sqrt_nonneg _)⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hf : ContinuousOn (fun p : ℝ × Point n => w p.1 p.2 - δ * ‖p.2‖ ^ 2) K :=
    (hc.mono (show K ⊆ Icc 0 T ×ˢ (univ : Set (Point n)) from fun _ hp => ⟨hp.1,mem_univ _⟩)).sub
      (((continuous_const (y := δ)).mul ((continuous_snd (X := ℝ) (Y := Point n)).norm.pow 2))).continuousOn
  obtain ⟨⟨t,x⟩,ht,hmax⟩ := hK.exists_isMaxOn ⟨_,hz⟩ hf
  have H (s : ℝ) (y : Point n) (hp : (s,y) ∈ K) :
      w s y - δ * ‖y‖ ^ 2 ≤ w t x - δ * ‖x‖ ^ 2 := @hmax (s,y) hp
  refine ⟨t,ht.1,x,fun s hs y => ?_⟩
  by_cases hy : y ∈ closedBall (0 : Point n) R
  · exact H s y ⟨hs,hy⟩
  apply le_trans _ (H 0 0 hz)
  simp only [mem_closedBall, dist_zero_right, not_le] at hy
  have h1 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hb 0 ⟨le_rfl,hT⟩ 0)) hd.le)
  have h2 : (M - w 0 0) / δ ≤ ‖y‖ ^ 2 :=
    h1.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.le 2)
  change w s y - δ * ‖y‖ ^ 2 ≤ w 0 0 - δ * ‖(0 : Point n)‖ ^ 2
  rw [norm_zero]
  nlinarith [hb s hs y, (div_le_iff₀ hd).mp h2]

end
end EAS.Viscous
#print axioms EAS.Viscous.penalty_contact
