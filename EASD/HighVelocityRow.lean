import EASD.HighDensityRow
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open SobolevSpace.VectorValued

variable (μ : Mollifier n)
include hk hs hd μ
theorem velocity_row_growth (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : StateSpace n (k+1)} {b : TimedFamily hk hs hd μ Y}
      {p : LocalExtraction b} (w : BoundedLimit p), NonnegativeData Y →
      ∀ t ∈ Icc (0:ℝ) b.T, (∀ s ∈ Ioo (0:ℝ) t, coefficientSize hk (w.state s) ≤ L) →
      ∀ (a : Fin (k+2) → Fin n) (i : Fin n), ‖w.uRow a i t‖^2 ≤ ‖w.uRow a i 0‖^2 + C * accum (fun s => highSize (w.state s)^2) t := by
  obtain ⟨B,hB,h⟩ := velocity_high_source hk hs hd hl
  have hm : 0 ≤ multiplicityBound n k := by unfold multiplicityBound; positivity
  refine ⟨rowFactor μ L (multiplicityBound n k) B,?_,?_⟩
  · have := commFactor_pos (μ:=μ) hl
    unfold rowFactor
    positivity
  intro Y b p w hp t ht hb a i
  apply w.velocity_local hp a i (w.high_cont hp) ht hl hm hB hb
  intro s j
  refine ⟨zero_le_one.trans (high_one _),?_,h _ (hb s j) (a,i)⟩
  rw [BoundedLimit.uRow,vProject_eq]
  exact (velocityRow_le _ _).trans ((topWordEnergy_coordinate_bound (w.state s).2 a).trans
    (high_majorants (w.state s)).2.1)

end
end EAS.Mild
#print axioms EAS.Mild.velocity_row_growth

