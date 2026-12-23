import EASD.MildShiftDerivatives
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



variable {u : Path (StateSpace n k) T}

def derivativePath (u : Path (StateSpace n k) T) (α : List (Fin n)) :=
  iteratedPartialDeriv α (shiftPath u) 0

omit [NeZero n] in
theorem derivativePath_apply (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (α : List (Fin n)) (s : Icc (0:ℝ) T) :
    derivativePath u α s = iteratedPartialDeriv α (shiftState (u s)) 0 := by
  have hh := @eval_partials n T (StateSpace n k) _ (stateNormed n k) (shiftPath u) hu s α
  exact (congrFun hh 0).symm

omit [NeZero n] in
theorem smooth_at_time (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (s : Icc (0:ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftState (u s)) :=
  @eval_spatial n T (StateSpace n k) _ (stateNormed n k) (shiftPath u) hu s

omit [NeZero n] in
theorem derivative_observed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : StateSpace n k →L[ℝ] F) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : StateSpace n k → HeatLp n p F)
    (hL : ∀ Z, ⇑(P Z) =ᵐ[volume] fun a => L (shiftState Z a))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (s : Icc (0:ℝ) T)
    {b : Pt n → F} (hb : Continuous b) (he : ⇑(P (u s)) =ᵐ[volume] b) (α : List (Fin n)) :
    ⇑(P (derivativePath u α s)) =ᵐ[volume] iteratedPartialDeriv α b := by
  have hc := smooth_at_time hu s
  have h : b = L ∘ shiftState (u s) :=
    Measure.eq_of_ae_eq (he.symm.trans (hL _)) hb (L.continuous.comp hc.continuous)
  have hh := @map_partials n (StateSpace n k) F _ (stateNormed n k) _ _ L _ hc α
  rw [h,hh,derivativePath_apply hu]
  apply (hL _).trans
  exact Eventually.of_forall fun x => congrArg L (partial_state hc α x)

end
end EAS.Mild
#print axioms EAS.Mild.derivativePath
#print axioms EAS.Mild.derivativePath_apply
#print axioms EAS.Mild.smooth_at_time
#print axioms EAS.Mild.derivative_observed