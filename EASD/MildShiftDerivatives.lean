import EASD.MildSpatialJoint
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε σ : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)


omit [NeZero n] in
theorem map_partials {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : X →L[ℝ] F) {f : Pt n → X}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (α : List (Fin n)) :
    iteratedPartialDeriv α (L ∘ f) = L ∘ iteratedPartialDeriv α f := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    simp only [iteratedPartialDeriv,ih,PDE.partialDeriv,Function.comp_apply]
    have hd := ((contDiff_top_iteratedPartialDeriv hf α).differentiable
      (by simp) x).hasFDerivAt
    exact congrArg (fun M : Pt n →L[ℝ] F => M (EuclideanSpace.single i 1))
      ((L.comp_hasFDerivAt hd).fderiv)

omit [NeZero n] in
theorem partial_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Pt n → F) (a : Pt n) (α : List (Fin n)) :
    iteratedPartialDeriv α (fun y => f (y+a)) = fun y => iteratedPartialDeriv α f (y+a) := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    simp only [iteratedPartialDeriv,ih,PDE.partialDeriv,fderiv_comp_add_right]

omit [NeZero n] in
theorem shiftState_add (Z : StateSpace n k) (a b : Pt n) :
    shiftState (shiftState Z b) a = shiftState Z (b+a) := by
  apply observe_injective
  rw [observe_shift,observe_shift,observe_shift,add_comm b a]
  exact Prod.ext (shift_add a b _) (shift_add a b _)

omit [NeZero n] in
theorem partial_state {Z : StateSpace n k} (h : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    (α : List (Fin n)) (a : Pt n) :
    shiftState (iteratedPartialDeriv α (shiftState Z) 0) a =
      iteratedPartialDeriv α (shiftState Z) a := by
  have he : stateTranslation n k a ∘ shiftState Z = fun b => shiftState Z (b+a) :=
    funext fun b => shiftState_add Z a b
  have hh := @map_partials n (StateSpace n k) (StateSpace n k) _ (stateNormed n k)
    _ (stateNormed n k) (stateTranslation n k a) _ h α
  rw [he] at hh
  have hp := @partial_translate n (StateSpace n k) _ (stateNormed n k) (shiftState Z) a α
  have hh := hp.symm.trans hh
  have hx := congrFun hh 0
  rw [zero_add] at hx
  exact hx.symm

end
end EAS.Mild
#print axioms EAS.Mild.map_partials
#print axioms EAS.Mild.partial_translate
#print axioms EAS.Mild.shiftState_add
#print axioms EAS.Mild.partial_state