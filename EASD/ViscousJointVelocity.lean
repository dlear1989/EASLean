import EASD.ViscousJointDensity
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
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

theorem TimedFamily.joint_velocity :
    Equicontinuous (fun j z => lowVelocity n k (translateAt (b.U j) z)) := by
  let H := uniform_columns hk
  have he (X : StateSpace n (k+1)) (a) :
      ‖lowVelocity n k (shiftState X a)‖ ≤ ‖lowVelocity n k X‖ :=
    (LinearIsometry.norm_map (shiftLp ∞ a) X.2.val.1).le
  refine joint_control (lowVelocity n k) he b.smooth
    (mul_nonneg H.choose_spec.1 (sizeLimit_nonneg Z)) b.nonneg ?_ (fun j => (b.time j).velocity)
  intro j s i
  exact (H.choose_spec.2 (b.smooth j) s [i] (by simp)).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (b.cap j s)) H.choose_spec.1)

theorem TimedFamily.shift_cap (j : ℕ) (z : Slab n b.T) :
    ‖translateAt (b.U j) z‖ ≤ sizeLimit Z :=
  (shiftState_bound z.1 (b.U j z.2)).trans (b.cap j z.2)

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.joint_velocity
#print axioms EAS.Mild.TimedFamily.shift_cap

