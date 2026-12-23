import EASD.MildPathProduct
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

def packFlux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] X) :
    (X × Y) →L[ℝ] (X × Y) →L[ℝ] (X × Y) :=
  post (ContinuousLinearMap.inl ℝ X Y)
    (B.bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))

def stateFlux (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    StateSpace n k →L[ℝ] StateSpace n k →L[ℝ] StateSpace n k :=
  @packFlux (DensitySpace n k) (VField n k) _ (Submodule.normedSpace (densityGraph n k))
    _ (Submodule.normedSpace (graph n (k+1) (Pt n))) (fluxComponent hk i)

theorem stateFlux_apply (i : Fin n) (X Y : StateSpace n k) :
    stateFlux hk i X Y = (fluxComponent hk i X.1 Y.2,0) := rfl

theorem flux_shift (i : Fin n) (a : Pt n) (R : DensitySpace n k) (U : VField n k) :
    shiftDensity a (fluxComponent hk i R U) =
      fluxComponent hk i (shiftDensity a R) (shiftGraph a U) := by
  apply density_ext
  rw [shiftMass]
  apply Lp.ext
  refine (shift_ae a _).trans ((translate_ae a (fluxComponent_ae hk i R U)).trans
    (EventuallyEq.trans ?_ (fluxComponent_ae hk i (shiftDensity a R) (shiftGraph a U)).symm))
  rw [shiftMass]
  filter_upwards [shift_ae a (massClass R),shift_ae a U.val.1] with x hx hy
  change _ = shiftLp 1 a (massClass R) x * shiftLp ∞ a U.val.1 x i
  rw [hx,hy]
  rfl

omit [NeZero n] in
theorem shift_pair_zero (a : Pt n) (R S : DensitySpace n k) (h : shiftDensity a R = S) :
    shiftState (R,(0 : VField n k)) a = (S,0) := by
  have hh : shiftState (0 : StateSpace n k) a = 0 := map_zero (stateTranslation n k a)
  have hv := congrArg Prod.snd hh
  exact Prod.ext h hv

theorem stateFlux_shift (i : Fin n) (a : Pt n) (X Y : StateSpace n k) :
    shiftState (stateFlux hk i X Y) a = stateFlux hk i (shiftState X a) (shiftState Y a) := by
  refine (congrArg (fun Z => shiftState Z a) (stateFlux_apply hk i X Y)).trans ?_
  exact (shift_pair_zero a _ _ (flux_shift hk i a X.1 Y.2)).trans
    (stateFlux_apply hk i (shiftState X a) (shiftState Y a)).symm

theorem flux_orbit (i : Fin n) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (stateProduct (stateFlux hk i) u u)) :=
  product_orbit (stateFlux hk i) (stateFlux_shift hk i) hu hu

end
end EAS.Mild
#print axioms EAS.Mild.packFlux
#print axioms EAS.Mild.stateFlux
#print axioms EAS.Mild.stateFlux_apply
#print axioms EAS.Mild.flux_shift
#print axioms EAS.Mild.shift_pair_zero
#print axioms EAS.Mild.stateFlux_shift
#print axioms EAS.Mild.flux_orbit