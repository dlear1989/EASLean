import EASD.MildAlignmentPoint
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞}
    (L : StateSpace n k →L[ℝ] F) (P : StateSpace n k → HeatLp n p F)
    (hL : ∀ X, ⇑(P X) =ᵐ[volume] fun a => L (shiftState X a))

include hk hL in
theorem evaluate_rep {f : Pt n → F} (hc : Continuous f)
    (he : ⇑(P Z) =ᵐ[volume] f) :
    (fun x => L (shiftState Z x)) = f :=
  Measure.eq_of_ae_eq ((hL _).symm.trans he)
    (L.continuous.comp (shiftState_continuous hk Z)) hc

omit [NeZero n] in
theorem map_lap_at {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] F) {g : Pt n → X} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : Pt n) :
    A (PDE.laplacian g x) = PDE.laplacian (A ∘ g) x := by
  unfold PDE.laplacian
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (congrFun (map_partials A hg [i,i]) x).symm

include hk hL in
theorem evaluate_lap {f : Pt n → F} (hc : Continuous f)
    (he : ⇑(P Z) =ᵐ[volume] f) (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z)) (x : Pt n) :
    L (shiftState (stateLap Z) x) = PDE.laplacian f x := by
  have hh := evaluate_rep hk L P hL hc he
  have hs : shiftState (stateLap Z) x = PDE.laplacian (shiftState Z) x := by
    have H := @lap_map n (StateSpace n k) (StateSpace n k) _ (stateNormed n k)
      _ (stateNormed n k) (stateTranslation n k x) (shiftState Z) hz
    have h : stateTranslation n k x ∘ shiftState Z = fun a => shiftState Z (a+x) :=
      funext fun a => shiftState_add Z x a
    rw [h] at H
    refine H.symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have ht := @partial_translate n (StateSpace n k) _ (stateNormed n k) (shiftState Z) x [i,i]
    have h0 := congrFun ht 0
    rw [zero_add] at h0
    exact h0
  rw [hs,← hh]
  exact @map_lap_at n F _ _ (StateSpace n k) _ (stateNormed n k) L _ hz x
end

end
end EAS.Mild
#print axioms EAS.Mild.evaluate_rep
#print axioms EAS.Mild.map_lap_at
#print axioms EAS.Mild.evaluate_lap

