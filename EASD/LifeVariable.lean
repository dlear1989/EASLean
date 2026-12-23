import EASD.LifeJBound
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
theorem variable_scalar {f D : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n}
    {M U B : ℝ} {C : ℝ → ℝ} (hB : 0 ≤ B) (hC : ∀ s, 0 ≤ C s) (hcont : Continuous C)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ M)
    (hi : ∀ x, ‖f 0 x‖ ≤ B)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖D t x + fderiv ℝ (f t) x (u t x)‖ ≤ C t) :
    ∀ a ∈ Icc (0:ℝ) T, ∀ y, ‖f a y‖ ≤ B + accum C a := by
  have h (r : ℝ) (hr : |r| ≤ 1) (a : ℝ) (ha : a ∈ Icc (0:ℝ) T) (y : Pt n) :
      r * f a y ≤ B + accum C a := by
    let v := fun t x => r * f t x - accum C t
    have hh (q : ℝ) : r*q ≤ ‖q‖ :=
      (le_abs_self _).trans (by rw [abs_mul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hr)
    have hv : Continuous v.uncurry :=
      (continuous_const.mul hc).sub ((accum_cont hcont).comp continuous_fst)
    apply sub_le_iff_le_add.mp
    refine first_interior (v:=v) (M:=M) (U:=U) hB hv.continuousOn
      (fun t h x => (sub_le_self _ (accum_pos hC h.1)).trans ((hh _).trans (hb t h x)))
      (fun x => by simpa [v,accum] using (hh _).trans (hi x)) ?_ a ha y
    intro t h x _
    have hd := ((ht t h x).const_mul r).sub (accum_dt hcont t)
    have hg := (((hx t h x).hasFDerivAt.const_mul r).sub_const (accum C t))
    refine ⟨hg.differentiableAt,hd.differentiableAt,fun _ _ => ⟨u t x,hu t h x,?_⟩⟩
    unfold v
    change HasDerivAt (fun s => r * f s x - accum C s) _ t at hd
    rw [hd.deriv,hg.fderiv]
    simp only [smul_apply,smul_eq_mul]
    linarith only [(hh _).trans (he t h x)]
  intro a ha y
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [h (-1) (by norm_num) a ha y]
  · simpa using h 1 (by norm_num) a ha y

theorem variable_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ → Pt n → E} {u : ℝ → Pt n → Pt n}
    {M U B : ℝ} {C : ℝ → ℝ} (hB : 0 ≤ B) (hC : ∀ s, 0 ≤ C s) (hcont : Continuous C)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ M)
    (hi : ∀ x, ‖f 0 x‖ ≤ B)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖D t x + fderiv ℝ (f t) x (u t x)‖ ≤ C t) :
    ∀ a ∈ Icc (0:ℝ) T, ∀ y, ‖f a y‖ ≤ B + accum C a := by
  intro a ha y
  obtain ⟨L,hL,hval⟩ := exists_dual_vector'' ℝ (f a y)
  have hl (z) : ‖L z‖ ≤ ‖z‖ := (L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hj : Continuous (Function.uncurry (fun t x => L (f t x))) := L.continuous.comp hc
  have hs (t) (h : t ∈ Ioo (0:ℝ) T) (x) :=
    L.hasFDerivAt.comp x (hx t h x).hasFDerivAt
  refine hval.ge.trans ((le_abs_self _).trans (variable_scalar
    (D:=fun t x => L (D t x)) hB hC hcont hj (fun t h x => (hl _).trans (hb t h x))
    (fun x => (hl _).trans (hi x)) hu (fun t h x => (hs t h x).differentiableAt)
    (fun t h x => L.hasFDerivAt.comp_hasDerivAt t (ht t h x)) ?_ a ha y))
  intro t h x
  change ‖L (D t x) + fderiv ℝ (L ∘ f t) x (u t x)‖ ≤ C t
  rw [(hs t h x).fderiv,ContinuousLinearMap.comp_apply,← map_add]
  exact (hl _).trans (he t h x)

end
end EAS.Mild
#print axioms EAS.Mild.variable_scalar
#print axioms EAS.Mild.variable_vector

