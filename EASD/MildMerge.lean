import EASD.MildAdvectKernel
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
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def mergePath (f g : Path (X × Y) T) : Path (X × Y) T :=
  ⟨fun s => ((f s).1,(g s).2),f.continuous.fst.prodMk g.continuous.snd⟩

omit [NeZero n] in
theorem merge_smooth {f g : Pt n → Path (X × Y) T}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a => mergePath (f a) (g a)) := by
  let A := (ContinuousLinearMap.inl ℝ X Y).comp (ContinuousLinearMap.fst ℝ X Y)
  let B := (ContinuousLinearMap.inr ℝ X Y).comp (ContinuousLinearMap.snd ℝ X Y)
  let H := A.compLeftContinuous ℝ (Icc (0:ℝ) T)
  let K := B.compLeftContinuous ℝ (Icc (0:ℝ) T)
  have he : (fun a => mergePath (f a) (g a)) = fun a => H (f a) + K (g a) := by
    funext a
    apply ContinuousMap.ext
    intro s
    change ((f a s).1,(g a s).2) = ((f a s).1,0) + (0,(g a s).2)
    simp
  rw [he]
  exact (H.contDiff.comp hf).add (K.contDiff.comp hg)
end

omit [NeZero n] in
theorem add_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (u+v)) := by
  have he : shiftPath (u+v) = fun a => shiftPath u a + shiftPath v a :=
    funext fun a => ContinuousMap.ext fun s => map_add (stateTranslation n k a) (u s) (v s)
  rw [he]
  exact hu.add hv

omit [NeZero n] in
theorem merge_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (hv : ContDiff ℝ (⊤ : ℕ∞) (shiftPath v)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (mergePath u v)) := by
  have he : shiftPath (mergePath u v) = fun a => mergePath (shiftPath u a) (shiftPath v a) :=
    funext fun a => ContinuousMap.ext fun s => rfl
  rw [he]
  exact @merge_smooth n T (DensitySpace n k) (VField n k) _
    (Submodule.normedSpace (densityGraph n k)) _ (Submodule.normedSpace (graph n (k+1) (Pt n)))
    (shiftPath u) (shiftPath v) hu hv

end
end EAS.Mild
#print axioms EAS.Mild.mergePath
#print axioms EAS.Mild.merge_smooth
#print axioms EAS.Mild.add_orbit
#print axioms EAS.Mild.merge_orbit

