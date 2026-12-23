import EASD.PenaltyGap
open EAS.MixedSobolev Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Scalar comparison with bounded drift, diffusion and a nonlocal gap.
The equation is only needed above the initial bound. -/
theorem penalty_comparison {v : ℝ → Point n → ℝ} {M B C ε U : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hc : ContinuousOn (fun p : ℝ × Point n => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ M)
    (hi : ∀ x, v 0 x ≤ B)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, B < v t x →
      ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (fun s => v s x) t ∧
      ∀ S : ℝ, (∀ y, v t y ≤ S) → ∃ z : Point n, ‖z‖ ≤ U ∧
      deriv (fun s => v s x) t ≤ ε * PDE.laplacian (v t) x -
        fderiv ℝ (v t) x z + C * (S - v t x)) :
    ∀ a ∈ Icc 0 T, ∀ y, v a y ≤ B := by
  intro a ha y
  by_contra! h
  let η := (v a y - B) / (a + 1)
  have ha0 := ha.1
  have he : 0 < η := div_pos (by linarith) (by linarith)
  let w := fun t x => v t x - η * t
  have hw : B < w a y := by
    have hh : η * (a+1) = v a y - B := div_mul_cancel₀ _ (by linarith)
    unfold w
    linarith
  have hwc : ContinuousOn (fun p : ℝ × Point n => w p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hc.sub (continuous_const.mul continuous_fst).continuousOn
  have hwb (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point n) : w t x ≤ M :=
    (sub_le_self _ (mul_nonneg he.le ht.1)).trans (hb t ht x)
  obtain ⟨r,t,x,S,hr,ht,hx,hs,hsmall,hm⟩ :=
    penalty_gap (D := ε * (2 * n)) (L := 2 * Real.sqrt M * U)
      (ha.1.trans ha.2) hC he hwc hwb ⟨a,ha,y,hw⟩
  have hwx := hx.trans_le (sub_le_self _ (by positivity))
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    rintro rfl
    simp [w] at hwx
    exact (hi x).not_gt hwx
  have hvx := hwx.trans_le (sub_le_self _ (mul_nonneg he.le ht.1))
  obtain ⟨hv,hd,hpde⟩ := hp t ⟨ht0,ht.2⟩ x hvx
  obtain ⟨z,hz,hineq⟩ := hpde (S + η*t) (fun u => sub_le_iff_le_add.mp (hs u))
  have htime : η ≤ deriv (fun s => v s x) t :=
    penalty_time ht0 ht.2 hd (fun s hst => (sub_le_sub_iff_right _).mp (hm s hst x))
  have hmax : IsMaxOn (fun u => v t u - r^2 * ‖u‖^2) univ x := by
    intro u _
    have hh := hm t ht u
    unfold w at hh
    dsimp
    linarith
  obtain ⟨hl,hdx⟩ := penalty_spatial hv (hmax.isLocalMax (Filter.univ_mem))
  have hloc : r * ‖x‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    linarith [hwb t ht x]
  have htr : -fderiv ℝ (v t) x z ≤ 2 * Real.sqrt M * U * r := by
    rw [hdx]
    have hn := (neg_le_abs _).trans (abs_real_inner_le_norm x z)
    calc
      _ = 2*r*(r*(-⟪x,z⟫_ℝ)) := by ring
      _ ≤ 2*r*(r*(‖x‖*‖z‖)) := by gcongr
      _ = 2*r*((r*‖x‖)*‖z‖) := by ring
      _ ≤ 2*r*(Real.sqrt M * U) := by gcongr
      _ = _ := by ring
  have hl' := mul_le_mul_of_nonneg_left hl hε
  unfold w at hsmall
  linarith only [htime,hsmall,hl',htr,hineq]

/-- The equation need only hold at interior times. -/
theorem comparison_interior {v : ℝ → Point n → ℝ} {M B C ε U : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hc : ContinuousOn (fun p : ℝ × Point n => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ M)
    (hi : ∀ x, v 0 x ≤ B)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, B < v t x →
      ContDiffAt ℝ 2 (v t) x ∧ DifferentiableAt ℝ (fun s => v s x) t ∧
      ∀ S : ℝ, (∀ y, v t y ≤ S) → ∃ z : Point n, ‖z‖ ≤ U ∧
      deriv (fun s => v s x) t ≤ ε * PDE.laplacian (v t) x -
        fderiv ℝ (v t) x z + C * (S - v t x)) :
    ∀ a ∈ Icc 0 T, ∀ y, v a y ≤ B := by
  intro a ha y
  by_cases hT : 0 < T
  · have hc' : ContinuousOn (fun t => v t y) (Icc 0 T) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht,mem_univ _⟩)
    have hcl : a ∈ closure (Ico 0 T) := by rwa [closure_Ico hT.ne]
    apply ContinuousWithinAt.closure_le (g := fun _ => B) hcl
      ((hc' a ha).mono Ico_subset_Icc_self) continuousWithinAt_const
    intro b hb'
    have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb'.2.le
    exact penalty_comparison hB hC hε
      (hc.mono (show Icc 0 b ×ˢ (univ : Set (Point n)) ⊆ _ from
        fun _ h => ⟨hsub h.1,h.2⟩))
      (fun t ht => hb t (hsub ht)) hi
      (fun t ht => hp t ⟨ht.1,ht.2.trans_lt hb'.2⟩) b ⟨hb'.1,le_rfl⟩ y
  · have ha' : a = 0 := le_antisymm (ha.2.trans (not_lt.mp hT)) ha.1
    rw [ha']
    exact hi y

end
end EAS.Viscous
#print axioms EAS.Viscous.penalty_comparison
#print axioms EAS.Viscous.comparison_interior
