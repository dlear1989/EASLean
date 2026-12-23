import EASD.HighDensitySource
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

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal


open scoped InnerProductSpace
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

open SobolevSpace.VectorValued

def quad (Y : StateSpace n (k+1)) :=
  1 + ‖densityHGraphCLM Y.1‖^2 + top Y.2 ^ 2

omit [NeZero n] in
theorem high_sq_le_quad (Y : StateSpace n (k+1)) : highSize Y ^ 2 ≤ 3 * quad Y := by
  let r := ‖densityHGraphCLM Y.1‖
  let v := top Y.2
  change (1+r+v)^2 ≤ 3*(1+r^2+v^2)
  nlinarith [sq_nonneg (1-r),sq_nonneg (1-v),sq_nonneg (r-v)]

omit [NeZero n] in
theorem quad_pos (Y : StateSpace n (k+1)) : 0 ≤ quad Y := by
  unfold quad
  positivity

theorem BoundedLimit.high_cont (hp : NonnegativeData Z) :
    Continuous (fun t => highSize (w.state t)) := by
  have hc : Continuous w.state := (w.strong_cont hp).comp continuous_projIcc
  exact (continuous_const.add (densityHGraphCLM.continuous.comp hc.fst).norm).add
    (top_continuous.comp hc.snd)

theorem BoundedLimit.quad_cont (hp : NonnegativeData Z) :
    Continuous (fun t => quad (w.state t)) := by
  have hc : Continuous w.state := (w.strong_cont hp).comp continuous_projIcc
  exact (continuous_const.add ((densityHGraphCLM.continuous.comp hc.fst).norm.pow 2)).add
    ((top_continuous.comp hc.snd).pow 2)

theorem BoundedLimit.rrow_sq (t : ℝ) :
    ∑ a, ‖w.rRow a t‖^2 = ‖densityHGraphCLM (w.state t).1‖^2 := by
  change _ = ‖(w.rH t).val‖^2
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem BoundedLimit.urow_sq (t : ℝ) :
    ∑ a : Sym (Fin n) (k+2), ∑ i, ‖w.uRow (word a) i t‖^2 =
      top (w.state t).2 ^ 2 := by
  rw [top_sq]
  apply Finset.sum_congr rfl
  intro a _
  simp only [BoundedLimit.uRow,vProject_eq]
  exact velocityRow_sq_sum _

end
end EAS.Mild
#print axioms EAS.Mild.high_sq_le_quad
#print axioms EAS.Mild.quad_pos
#print axioms EAS.Mild.BoundedLimit.high_cont
#print axioms EAS.Mild.BoundedLimit.quad_cont
#print axioms EAS.Mild.BoundedLimit.rrow_sq
#print axioms EAS.Mild.BoundedLimit.urow_sq

