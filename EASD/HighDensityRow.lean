import EASD.HighQuadratic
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

variable (μ : Mollifier n)
include hk hs hd μ
theorem density_row_growth (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : StateSpace n (k+1)} {b : TimedFamily hk hs hd μ Y}
      {p : LocalExtraction b} (w : BoundedLimit p), NonnegativeData Y →
      ∀ t ∈ Icc (0:ℝ) b.T, (∀ s ∈ Ioo (0:ℝ) t, coefficientSize hk (w.state s) ≤ L) →
      ∀ a, ‖w.rRow a t‖^2 ≤ ‖w.rRow a 0‖^2 + C * accum (fun s => highSize (w.state s)^2) t := by
  obtain ⟨B,hB,h⟩ := density_high_source hk hl
  have hm : 0 ≤ multiplicityBound n k := by unfold multiplicityBound; positivity
  refine ⟨rowFactor μ L (multiplicityBound n k) B,?_,?_⟩
  · have := commFactor_pos (μ:=μ) hl
    unfold rowFactor
    positivity
  intro Y b p w hp t ht hb a
  obtain ⟨R,hR⟩ := h w a
  choose Q g hg hloc hq hh using hR
  have he (φ : Test n) : w.rowRhs (w.rRow a) g φ = fun t =>
      (-1:ℝ)^a.toList.length * tested (VectorValued.iteratedPartialDerivTest a.toList φ)
        (liftSlab b.ht.le (transportR p.rho p.velocity)) t := by
    funext t
    exact (hh t φ).trans (congrArg (_ * ·) (w.density_pair t (Q t) (hq t) _))
  refine w.row_local (f:=w.rRow a)
    (fun t => (wkpCoordinateCLM_norm_le a (w.rH t)).trans (w.rH_bound t)) hg
    (w.rRow_weak hp a) ?_ ?_ (w.high_cont hp) ht hl hm hB hb ?_
  · intro φ
    rw [he]
    exact continuous_const.mul (tested_cont _ (lift_cont b.ht.le p.transport_limit.cont))
  · intro φ t ht
    simp only [w.rRow_pair,he]
    let ψ := VectorValued.iteratedPartialDerivTest a.toList φ
    exact (p.tested_limit (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport ht).const_mul _

  · intro s j
    exact ⟨zero_le_one.trans (high_one _),(wkpCoordinateCLM_norm_le a (w.rH s)).trans
      (high_majorants (w.state s)).2.2.1,hloc s (hb s j)⟩

end
end EAS.Mild
#print axioms EAS.Mild.density_row_growth

