import EASD.MildPointRate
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


omit [NeZero n] in
theorem evaluate_time {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : X →L[ℝ] X) (L : X →L[ℝ] F)
    (g : ℝ → X) (b c : X) (ε : ℝ) (hg : HasDerivAt g (b + ε • c) t) :
    HasDerivAt (fun s => L (A (g s))) (L (A b) + ε • L (A c)) t := by
  have hh := map_time (L.comp A) g _ hg
  rw [map_add,map_smul] at hh
  exact hh

omit [NeZero n] in
theorem move_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a b c d : F} (ε : ℝ) (hh : HasDerivAt f (a + ε • b) t)
    (hf : f = g) (ha : a = c) (hb : b = d) : HasDerivAt g (c + ε • d) t := by
  rwa [hf,ha,hb] at hh

include hk in
theorem observed_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (L : StateSpace n k →L[ℝ] F) (P : StateSpace n k → HeatLp n p F)
    (hL : ∀ X, ⇑(P X) =ᵐ[volume] fun a => L (shiftState X a))
    (g : ℝ → StateSpace n k) (B : StateSpace n k)
    (hg : HasDerivAt g (B + ε • stateLap (g t)) t)
    (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState (g t)))
    (f : ℝ → Pt n → F) (b : Pt n → F)
    (hf : ∀ s, Continuous (f s)) (he : ∀ s, ⇑(P (g s)) =ᵐ[volume] f s)
    (hc : Continuous b) (hb : ⇑(P B) =ᵐ[volume] b) (x : Pt n) :
    HasDerivAt (fun s => f s x) (b x + ε • PDE.laplacian (f t) x) t := by
  have hh := @evaluate_time t (StateSpace n k) F _ (stateNormed n k) _ _
    (stateTranslation n k x) L g B (stateLap (g t)) ε hg
  have hv : (fun s => L (stateTranslation n k x (g s))) = fun s => f s x :=
    funext fun s => congrFun (evaluate_rep hk L P hL (hf s) (he s)) x
  have h1 : L (stateTranslation n k x B) = b x :=
    congrFun (evaluate_rep hk L P hL hc hb) x
  have h2 : L (stateTranslation n k x (stateLap (g t))) = PDE.laplacian (f t) x :=
    evaluate_lap hk L P hL (hf t) (he t) hz x
  exact move_time ε hh hv h1 h2

end
end EAS.Mild
#print axioms EAS.Mild.evaluate_time
#print axioms EAS.Mild.move_time
#print axioms EAS.Mild.observed_time

