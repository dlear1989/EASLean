import EASD.MildTimeRegular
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

variable {hT : 0 ≤ T}

theorem TimeReg.add (h : TimeReg hT m u) (g : TimeReg hT m v) : TimeReg hT m (u+v) := by
  induction m generalizing u v with
  | zero => exact add_orbit h.space g.space
  | succ m ih =>
    let a := Classical.choose h.2
    have ha := (Classical.choose_spec h.2).1
    have da := (Classical.choose_spec h.2).2
    let b := Classical.choose g.2
    have hb := (Classical.choose_spec g.2).1
    have db := (Classical.choose_spec g.2).2
    refine ⟨add_orbit h.space g.space,a+b,ih ha hb,?_⟩
    intro t ht
    exact @rate_add t (StateSpace n k) _ (stateNormed n k)
      (curve hT u) (curve hT v) _ _ (da t ht) (db t ht)

theorem TimeReg.smul (h : TimeReg hT m u) (c : ℝ) : TimeReg hT m (c • u) := by
  induction m generalizing u with
  | zero => exact smul_orbit h.space c
  | succ m ih =>
    let a := Classical.choose h.2
    have ha := (Classical.choose_spec h.2).1
    have da := (Classical.choose_spec h.2).2
    refine ⟨smul_orbit h.space c,c • a,ih ha,?_⟩
    intro t ht
    exact @rate_smul t (StateSpace n k) _ (stateNormed n k)
      (curve hT u) _ c (da t ht)

theorem TimeReg.product (h : TimeReg hT m u) (g : TimeReg hT m v)
    (L : StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k)
    (he : ∀ a X Y, shiftState (L X Y) a = L (shiftState X a) (shiftState Y a)) :
    TimeReg hT m (stateProduct L u v) := by
  induction m generalizing u v with
  | zero => exact product_orbit L he h.space g.space
  | succ m ih =>
    let a := Classical.choose h.2
    have ha := (Classical.choose_spec h.2).1
    have da := (Classical.choose_spec h.2).2
    let b := Classical.choose g.2
    have hb := (Classical.choose_spec g.2).1
    have db := (Classical.choose_spec g.2).2
    refine ⟨product_orbit L he h.space g.space,
      stateProduct L a v + stateProduct L u b,
      (ih ha g.lower).add (ih h.lower hb),?_⟩
    intro t ht
    exact @rate_product t (StateSpace n k) _ (stateNormed n k)
      (curve hT u) (curve hT v) _ _ L (da t ht) (db t ht)

theorem time_sum_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X → Prop) (x : X) (_h : P x)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : P ((0:ℝ) • x))
    (f : Fin n → X) (hf : ∀ i, P (f i)) : P (∑ i, f i) := by
  apply Finset.sum_induction
  · exact ha
  · simpa only [zero_smul] using hs
  · exact fun i _ => hf i

theorem TimeReg.sum (h : TimeReg hT m u) (f : Fin n → Path (StateSpace n k) T)
    (hf : ∀ i, TimeReg hT m (f i)) : TimeReg hT m (∑ i, f i) :=
  @time_sum_aux n (Path (StateSpace n k) T) _ (@pathNormed (StateSpace n k) _ (stateNormed n k) T)
    (TimeReg hT m) u h (fun _ _ ha hb => ha.add hb) (h.smul 0) f hf

theorem time_neg_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X → Prop) (x : X) (h : P ((-1:ℝ) • x)) : P (-x) := by simpa using h

theorem TimeReg.neg (h : TimeReg hT m u) : TimeReg hT m (-u) :=
  @time_neg_aux (Path (StateSpace n k) T) _ (@pathNormed (StateSpace n k) _ (stateNormed n k) T)
    (TimeReg hT m) u (h.smul (-1))

end
end EAS.Mild
#print axioms EAS.Mild.time_sum_aux
#print axioms EAS.Mild.time_neg_aux
#print axioms EAS.Mild.TimeReg.add
#print axioms EAS.Mild.TimeReg.smul
#print axioms EAS.Mild.TimeReg.product
#print axioms EAS.Mild.TimeReg.sum
#print axioms EAS.Mild.TimeReg.neg

