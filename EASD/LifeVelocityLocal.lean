import EASD.LifeRowLocal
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
theorem BoundedLimit.velocity_local (hp : NonnegativeData Z) (a : Fin (k+2) → Fin n) (i : Fin n)
    {X : ℝ → ℝ} {L A D : ℝ} (hx : Continuous X) (ht : t ∈ Icc (0:ℝ) b.T)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hb : ∀ s ∈ Ioo (0:ℝ) t, coefficientSize hk (w.state s) ≤ L)
    (hr : ∀ s ∈ Ioo (0:ℝ) t, 0 ≤ X s ∧ ‖w.uRow a i s‖ ≤ A*X s ∧
      ‖w.uSource a i s‖ ≤ D*X s) :
    ‖w.uRow a i t‖^2 ≤ ‖w.uRow a i 0‖^2 + rowFactor μ L A D * accum (fun s => X s ^ 2) t := by
  obtain ⟨B,hB⟩ := w.uSource_cap a i
  refine w.row_local (f:=w.uRow a i) (fun t =>
    ((vProject i).le_opNorm (w.topU a t)).trans
      (mul_le_mul_of_nonneg_left (w.topU_bound a t) (vProject i).opNorm_nonneg)) hB
    (w.uRow_weak a i) ?_ ?_ hx ht hl ha hd hb hr
  · intro φ
    rw [show w.rowRhs (w.uRow a i) (w.uSource a i) φ = _ from funext (w.uRhs_pair a i φ)]
    exact continuous_const.mul (tested_cont _ (p.accCoord_cont hp i))
  · intro φ t ht
    simp only [w.uRow_pair,w.uRhs_pair]
    exact (p.velTest_deriv hp i _ ht).const_mul _


end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.velocity_local

