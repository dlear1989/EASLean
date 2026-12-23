import EASD.MildDensityTest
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
theorem map_time {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (f : ℝ → X)
    (v : X) (h : HasDerivAt f v t) : HasDerivAt (fun s => L (f s)) (L v) t :=
  L.hasFDerivAt.comp_hasDerivAt t h

omit [NeZero n] in
theorem density_rate (h : HasDerivAt (curve hT u) (curve hT v t) t) :
    HasDerivAt (densityCurve hT u) (densityCurve hT v t) t :=
  @map_time t (StateSpace n k) (W^{k,2}(ℝ^n)) _ (stateNormed n k) _ _
    (densityHGraphCLM.comp (ContinuousLinearMap.fst ℝ _ _)) (curve hT u) (curve hT v t) h

omit [NeZero n] in
theorem velocity_rate (h : HasDerivAt (curve hT u) (curve hT v t) t) :
    HasDerivAt (fun s => (curve hT u s).2) (curve hT v t).2 t :=
  @map_time t (StateSpace n k) (VField n k) _ (stateNormed n k) _
    (Submodule.normedSpace (graph n (k+1) (Pt n))) (ContinuousLinearMap.snd ℝ _ _)
    (curve hT u) (curve hT v t) h

omit [NeZero n] in
theorem observe_density_rep {X : StateSpace n k} {Y : StateSpace n m}
    (he : observe n k X = observe n m Y) {b : Pt n → ℝ}
    (hb : ⇑(massClass X.1) =ᵐ[volume] b) :
    baseRepresentative (densityHGraphCLM Y.1) =ᵐ[volume] b := by
  have hh : massClass X.1 = massClass Y.1 := congrArg Prod.fst he
  rw [hh] at hb
  exact (mass_base _).symm.trans hb

end
end EAS.Mild
#print axioms EAS.Mild.map_time
#print axioms EAS.Mild.density_rate
#print axioms EAS.Mild.velocity_rate
#print axioms EAS.Mild.observe_density_rep

