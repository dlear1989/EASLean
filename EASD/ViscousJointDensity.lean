import EASD.ViscousJointControl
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

theorem TimedFamily.smooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (shiftPath (b.U j)) :=
  shiftPath_smooth b.ht.le (orderBound hk) (Nat.succ_pos k) hs hd (b.pos j) μ (b.pos j) Z (b.solves j)

def TimedFamily.rep (j : ℕ) := Classical.choice (spatial_of_orbit (orderBound hk) (b.smooth j))

def sizeLimit (Z : StateSpace n (k+1)) := (1+n:ℝ)*(2*initialSize Z)

omit [NeZero n] in
theorem sizeLimit_nonneg (Z : StateSpace n (k+1)) : 0 ≤ sizeLimit Z := by
  have ha := zero_le_one.trans (initial_one Z)
  unfold sizeLimit
  positivity

theorem TimedFamily.cap (j : ℕ) (s : Icc (0:ℝ) b.T) : ‖b.U j s‖ ≤ sizeLimit Z :=
  ((b.U j).norm_coe_le_norm s).trans (b.bound j)

theorem TimedFamily.joint_density :
    Equicontinuous (fun j z => weakR n k (translateAt (b.U j) z)) := by
  let H := uniform_flux_control hk (sizeLimit Z) (sizeLimit_nonneg Z)
  have hm := H.choose_spec.1
  have hM := H.choose_spec.2
  let A := hBase n (k-1)
  have he (X : StateSpace n (k+1)) (a) : ‖weakR n k (shiftState X a)‖ ≤ ‖weakR n k X‖ := by
    rw [weakR_shift,LinearIsometry.norm_map]
  refine joint_control (weakR n k) he b.smooth (mul_nonneg A.opNorm_nonneg hm)
    (mul_nonneg A.opNorm_nonneg b.nonneg) ?_ ?_
  · intro j s i
    exact (congrArg norm (weakR_lower (derivativePath (b.U j) [i] s))).le.trans
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((low_word_bound hk (by omega : k-1 ≤ k+1) (b.smooth j) s [i] (by simp; omega)).trans
        (hM _ (b.cap j s)).1) A.opNorm_nonneg))
  intro j s r
  have hh := congrArg₂ (· - ·) (weakR_lower (b.U j s)) (weakR_lower (b.U j r))
  have ha := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((b.time j).density s r) A.opNorm_nonneg)
  rw [map_sub,← mul_assoc] at ha
  exact (congrArg norm hh).le.trans ha

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.smooth
#print axioms EAS.Mild.TimedFamily.rep
#print axioms EAS.Mild.sizeLimit_nonneg
#print axioms EAS.Mild.TimedFamily.cap
#print axioms EAS.Mild.TimedFamily.joint_density

