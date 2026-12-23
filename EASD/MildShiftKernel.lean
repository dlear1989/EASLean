import EASD.MildShiftStep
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

variable (a : Pt n) {σ ε : ℝ}
theorem translated_compare {X Y X' Y' : BaseSpace n} (ht : 0 < t)
    (h : shiftBase a X = X') (hr : regularBase X)
    (p : ∀ u, ContDiff ℝ 1 u → ⇑X.2 =ᵐ[volume] u → physicalStep σ t u X Y)
    (q : ∀ u, ContDiff ℝ 1 u → ⇑X'.2 =ᵐ[volume] u → physicalStep σ t u X' Y') :
    shiftBase a Y = Y' := by
  obtain ⟨u,hc,he⟩ := hr
  have hh : ⇑X'.2 =ᵐ[volume] translate a u := by
    rw [← h]
    exact (shift_ae a X.2).trans (translate_ae a he)
  exact step_unique h (translate_step a ht (p u hc he))
    (q _ (hc.comp (contDiff_id.add contDiff_const)) hh)

variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
theorem translated_kernel :
    ∀ r : ℝ, 0 < r → ∀ Z W, shiftBase a (observe n k Z) = observe n k W →
      shiftBase a (observe n k ((easKernel hk0 hk hs hd hε).op r Z Z)) =
        observe n k ((easKernel hk0 hk hs hd hε).op r W W) :=
  fun _ hr Z W h => translated_compare a (mul_pos hε hr) h (regular_observe Z hk)
    (step_observed hk hk0 hs hd hε hr Z) (step_observed hk hk0 hs hd hε hr W)

include hε in
theorem translated_free {Z W : StateSpace n k} (h : shiftBase a (observe n k Z) = observe n k W)
    (T : ℝ) (s : Icc (0:ℝ) T) :
    shiftBase a (observe n k (freePath hk ε T Z s)) = observe n k (freePath hk ε T W s) := by
  rcases s.property.1.eq_or_lt with hz|hp
  · have hs0 : s = ⟨0,le_rfl,hz.trans_le s.property.2⟩ := Subtype.ext hz.symm
    rw [hs0,freePath_initial hk ε (hz.trans_le s.property.2),freePath_initial hk ε (hz.trans_le s.property.2)]
    exact h
  have h1 := freePath_trace hk hε Z s hp
  have h2 := freePath_trace hk hε W s hp
  have ht := mul_pos hε hp
  have hr : shiftLp 1 a (massClass Z.1) = massClass W.1 := congrArg Prod.fst h
  have hv : shiftLp ∞ a Z.2.val.1 = W.2.val.1 := congrArg Prod.snd h
  apply Prod.ext
  · apply Lp.ext
    have hh := shift_ae a (massClass Z.1)
    rw [hr] at hh
    have hg := gaussian_translate a ht hh
    exact (shift_ae a _).trans ((translate_ae a h1.1).trans
      ((EventuallyEq.of_eq hg.symm).trans h2.1.symm))
  · apply Lp.ext
    have hh := shift_ae a Z.2.val.1
    rw [hv] at hh
    have hg := gaussian_translate a ht hh
    exact (shift_ae a _).trans ((translate_ae a h1.2).trans
      ((EventuallyEq.of_eq hg.symm).trans h2.2.symm))

theorem translated_solution {T : ℝ} (hT : 0 ≤ T) {Z W : StateSpace n k}
    (h : shiftBase a (observe n k Z) = observe n k W) {u v : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    (hv : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T W) v) :
    ∀ s, shiftBase a (observe n k (u s)) = observe n k (v s) :=
  compare_solutions (easKernel hk0 hk hs hd hε) hT (easKernel hk0 hk hs hd hε)
    ((shiftBase a).comp (observe n k)) (observe n k) (translated_kernel a hk hk0 hs hd hε)
    (translated_free a hk hε h T) hu hv

end
end EAS.Mild
#print axioms EAS.Mild.translated_compare
#print axioms EAS.Mild.translated_kernel
#print axioms EAS.Mild.translated_free
#print axioms EAS.Mild.translated_solution