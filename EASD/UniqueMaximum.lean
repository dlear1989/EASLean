import EASD.UniqueAlignment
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
open EAS.Viscous
open scoped InnerProductSpace
theorem first_spatial {v : Pt n → ℝ} {x : Pt n} {δ : ℝ}
    (hv : DifferentiableAt ℝ v x)
    (hm : IsLocalMax (fun y => v y - δ * ‖y‖ ^ 2) x) :
    ∀ z, fderiv ℝ v x z = δ * (2 * ⟪x,z⟫_ℝ) := by
  intro z
  have hd := hv.hasFDerivAt.sub
    (((hasFDerivAt_id x).norm_sq).const_mul δ)
  have he := hd.fderiv.symm.trans hm.fderiv_eq_zero
  have hz := DFunLike.congr_fun (sub_eq_zero.mp he) z
  simpa [two_smul, two_mul, mul_add] using hz

theorem first_comparison {v : ℝ → Pt n → ℝ} {M B U : ℝ}
    (hB : 0 ≤ B)
    (hc : ContinuousOn (fun p : ℝ × Pt n => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ M)
    (hi : ∀ x, v 0 x ≤ B)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, B < v t x →
      DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (fun s => v s x) t ∧
      ∀ S : ℝ, (∀ y, v t y ≤ S) → ∃ z : Pt n, ‖z‖ ≤ U ∧
      deriv (fun s => v s x) t ≤ -
        fderiv ℝ (v t) x z) :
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
  have hwc : ContinuousOn (fun p : ℝ × Pt n => w p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hc.sub (continuous_const.mul continuous_fst).continuousOn
  have hwb (t : ℝ) (ht : t ∈ Icc 0 T) (x : Pt n) : w t x ≤ M :=
    (sub_le_self _ (mul_nonneg he.le ht.1)).trans (hb t ht x)
  obtain ⟨r,t,x,S,hr,ht,hx,hs,hsmall,hm⟩ :=
    penalty_gap (D := 0) (L := 2 * Real.sqrt M * U)
      (ha.1.trans ha.2) (le_refl 0) he hwc hwb ⟨a,ha,y,hw⟩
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
  have hdx := first_spatial hv (hmax.isLocalMax (Filter.univ_mem))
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
  unfold w at hsmall
  linarith only [htime,hsmall,htr,hineq]

/-- The equation need only hold at interior times. -/
theorem first_interior {v : ℝ → Pt n → ℝ} {M B U : ℝ}
    (hB : 0 ≤ B)
    (hc : ContinuousOn (fun p : ℝ × Pt n => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, v t x ≤ M)
    (hi : ∀ x, v 0 x ≤ B)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, B < v t x →
      DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (fun s => v s x) t ∧
      ∀ S : ℝ, (∀ y, v t y ≤ S) → ∃ z : Pt n, ‖z‖ ≤ U ∧
      deriv (fun s => v s x) t ≤ -
        fderiv ℝ (v t) x z) :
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
    exact first_comparison hB
      (hc.mono (show Icc 0 b ×ˢ (univ : Set (Pt n)) ⊆ _ from
        fun _ h => ⟨hsub h.1,h.2⟩))
      (fun t ht => hb t (hsub ht)) hi
      (fun t ht => hp t ⟨ht.1,ht.2.trans_lt hb'.2⟩) b ⟨hb'.1,le_rfl⟩ y
  · have ha' : a = 0 := le_antisymm (ha.2.trans (not_lt.mp hT)) ha.1
    rw [ha']
    exact hi y

end
end EAS.Mild
#print axioms EAS.Mild.first_spatial
#print axioms EAS.Mild.first_comparison
#print axioms EAS.Mild.first_interior

