import EASD.PenaltyDerivatives
open EAS.MixedSobolev Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Choose a penalized contact strictly above B with small nonlocal gap.
The supremum of w itself need not be attained. -/
theorem penalty_gap {w : ℝ → Point n → ℝ} {M B C η D L : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hη : 0 < η)
    (hc : ContinuousOn (fun p : ℝ × Point n => w p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, w t x ≤ M)
    (hex : ∃ t ∈ Icc 0 T, ∃ x, B < w t x) :
    ∃ (r : ℝ) (t : ℝ) (x : Point n) (S : ℝ), 0 < r ∧ t ∈ Icc 0 T ∧
      B < w t x - r^2 * ‖x‖^2 ∧ (∀ y, w t y ≤ S) ∧
      D*r^2 + L*r + C*(S - w t x) < η ∧
      ∀ s ∈ Icc 0 T, ∀ y, w s y - r^2 * ‖y‖^2 ≤ w t x - r^2 * ‖x‖^2 := by
  let A := {z : ℝ | ∃ t ∈ Icc 0 T, ∃ x, z = w t x}
  have ha : BddAbove A := by
    refine ⟨M, ?_⟩
    rintro z ⟨t,ht,x,rfl⟩
    exact hb t ht x
  obtain ⟨a,haT,u,hu⟩ := hex
  have hau : w a u ∈ A := ⟨a,haT,u,rfl⟩
  let S := sSup A
  have hS : B < S := hu.trans_le (le_csSup ha hau)
  have he : 0 < η / (C+1) := by positivity
  obtain ⟨z,⟨s,hs,y,rfl⟩,hz⟩ := exists_lt_of_lt_csSup
    (show A.Nonempty from ⟨_,hau⟩) (max_lt hS (sub_lt_self S he))
  have hy := (max_lt_iff.mp hz)
  have hg : C * (S - w s y) < η := by
    have hg' := (lt_div_iff₀ (by linarith : 0 < C+1)).mp
      (show S - w s y < η/(C+1) by linarith [hy.2])
    have hsy : w s y ≤ S := le_csSup ha ⟨s,hs,y,rfl⟩
    nlinarith
  let f := fun r : ℝ => w s y - r^2 * ‖y‖^2
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), B < f r :=
    (hf.continuousWithinAt).eventually (Ioi_mem_nhds (by simpa [f] using hy.1))
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), D*r^2 + L*r + C*(S - f r) < η := by
    have hcont : Continuous (fun r : ℝ => D*r^2 + L*r + C*(S - f r)) := by fun_prop
    exact hcont.continuousWithinAt.eventually (Iio_mem_nhds (by simpa [f] using hg))
  obtain ⟨r,⟨hr1,hr2⟩,hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  obtain ⟨t,ht,x,hm⟩ := penalty_contact hT (sq_pos_of_pos hr0) hc hb
  have hx : f r ≤ w t x - r^2 * ‖x‖^2 := hm s hs y
  refine ⟨r,t,x,S,hr0,ht,hr1.trans_le hx,fun v => le_csSup ha ⟨t,ht,v,rfl⟩,?_,hm⟩
  have hx' := hx.trans (sub_le_self _ (by positivity))
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hx' S) hC) _) hr2

end
end EAS.Viscous
#print axioms EAS.Viscous.penalty_gap
