import EASD.UniqueForced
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

theorem forced_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f D : ℝ → Pt n → E} {u : ℝ → Pt n → Pt n}
    {M U B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : Continuous f.uncurry)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖f t x‖ ≤ M)
    (hi : ∀ x, ‖f 0 x‖ ≤ B)
    (hu : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hx : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (f t))
    (ht : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    (he : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖D t x + fderiv ℝ (f t) x (u t x)‖ ≤ C) :
    ∀ a ∈ Icc (0:ℝ) T, ∀ y, ‖f a y‖ ≤ B + C*a := by
  intro a ha y
  obtain ⟨L,hL,hval⟩ := exists_dual_vector'' ℝ (f a y)
  have hl (z) : ‖L z‖ ≤ ‖z‖ := (L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hj : Continuous (Function.uncurry (fun t x => L (f t x))) := L.continuous.comp hc
  have hs (t) (h : t ∈ Ioo (0:ℝ) T) (x) :=
    L.hasFDerivAt.comp x (hx t h x).hasFDerivAt
  refine hval.ge.trans ((le_abs_self _).trans (forced_scalar
    (D:=fun t x => L (D t x)) hB hC hj (fun t h x => (hl _).trans (hb t h x))
    (fun x => (hl _).trans (hi x)) hu (fun t h x => (hs t h x).differentiableAt)
    (fun t h x => L.hasFDerivAt.comp_hasDerivAt t (ht t h x)) ?_ a ha y))
  intro t h x
  change ‖L (D t x) + fderiv ℝ (L ∘ f t) x (u t x)‖ ≤ C
  rw [(hs t h x).fderiv,ContinuousLinearMap.comp_apply,← map_add]
  exact (hl _).trans (he t h x)

end
end EAS.Mild
#print axioms EAS.Mild.forced_vector

