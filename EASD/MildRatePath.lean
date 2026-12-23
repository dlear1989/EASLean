import EASD.MildLiftDerivative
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
theorem smul_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (c • u)) := by
  have he : shiftPath (c • u) = fun a => c • shiftPath u a :=
    funext fun a => ContinuousMap.ext fun s => map_smul (stateTranslation n k a) c (u s)
  rw [he]
  exact (show ContDiff ℝ (⊤ : ℕ∞) (fun _ : Pt n => c) from contDiff_const).smul hu

omit [NeZero n] in
theorem lap_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (pathLap u)) := by
  have hh := neg_sum_orbit (fun i => derivativePath u [i,i])
    (fun i => derivative_orbit hu [i,i])
  have he : shiftPath (-(pathLap u)) = fun a => -shiftPath (pathLap u) a :=
    funext fun a => ContinuousMap.ext fun s => map_neg (stateTranslation n k a) (pathLap u s)
  change ContDiff ℝ (⊤ : ℕ∞) (shiftPath (-(pathLap u))) at hh
  rw [he] at hh
  simpa only [neg_neg] using hh.neg

def ratePath (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n) (ε : ℝ) (u : Path (StateSpace n k) T) :=
  easSource hk0 hk hs hd μ u + ε • pathLap u

theorem rate_orbit (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath (ratePath hk0 hk hs hd μ ε u)) :=
  add_orbit (easSource_orbit hk hk0 hs hd μ hu) (smul_orbit (lap_orbit hu) ε)

theorem mollified_rate (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (curve hT u) (curve hT (ratePath hk0 hk hs hd μ ε u) t) t := by
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  have he := congrFun (curve_lap hT hc) t
  have hh := mollified_strong hT hk hk0 hs hd hε μ hδ Z hu ht
  change stateLap (curve hT u t) = _ at he
  rw [he] at hh
  exact hh

end
end EAS.Mild
#print axioms EAS.Mild.smul_orbit
#print axioms EAS.Mild.lap_orbit
#print axioms EAS.Mild.ratePath
#print axioms EAS.Mild.rate_orbit
#print axioms EAS.Mild.mollified_rate

