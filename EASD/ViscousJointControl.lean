import EASD.ViscousSpaceControl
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

abbrev Slab (n : ℕ) (T : ℝ) := Pt n × Icc (0:ℝ) T

def translateAt (u : Path (StateSpace n (k+1)) T) (z : Slab n T) :=
  shiftState (u z.2) z.1

omit [NeZero n] in
theorem sub_control {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : X →L[ℝ] F) (A : X →L[ℝ] X)
    (h : ∀ x, ‖P (A x)‖ ≤ ‖P x‖) (x y : X) : ‖P (A x) - P (A y)‖ ≤ ‖P x - P y‖ := by
  simpa only [map_sub] using h (x-y)

omit [NeZero n] in
theorem joint_control {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : StateSpace n (k+1) →L[ℝ] F)
    (hp : ∀ X a, ‖P (shiftState X a)‖ ≤ ‖P X‖)
    {U : ℕ → Path (StateSpace n (k+1)) T}
    (hu : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (shiftPath (U j)))
    {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hb : ∀ j s i, ‖P (derivativePath (U j) [i] s)‖ ≤ M)
    (ht : ∀ j s r, ‖P (U j s) - P (U j r)‖ ≤ C * ‖s.val - r.val‖) :
    Equicontinuous (fun j z => P (translateAt (U j) z)) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun d => (n*M+C)*d)
    (by simpa using (tendsto_const_nhds (x := (n:ℝ)*M+C)).mul (tendsto_id (x := 𝓝 (0:ℝ))))
  intro z w j
  rw [dist_eq_norm,add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P (shiftState (U j z.2) w.1)) _).trans
  apply add_le_add
  · apply (space_control P hp (hu j) z.2 (hb j z.2) _ _).trans
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_max_left _ _) (by positivity)
  · have hh := @sub_control (StateSpace n (k+1)) F _ (stateNormed n (k+1)) _ _ P
      (stateTranslation n (k+1) w.1) (fun X => hp X _) (U j z.2) (U j w.2)
    apply (hh.trans (ht j z.2 w.2)).trans
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact le_max_right _ _) hc

end
end EAS.Mild
#print axioms EAS.Mild.sub_control
#print axioms EAS.Mild.joint_control

