import EASD.StrongAcceleration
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

open SobolevSpace.VectorValued
theorem BoundedLimit.uRow_pair (a : Fin (k+2) → Fin n) (i : Fin n) (φ : Test n) (t : ℝ) :
    rowTest φ (w.uRow a i t) = (-1:ℝ)^(k+2) *
      tested (iteratedPartialDerivTest (List.ofFn a) φ) (p.velCoord i) t := by
  rw [← w.velocity_base_pair,baseTestU,BoundedLimit.uRow,BoundedLimit.topU,vProject_eq,
    rowTest_volume]
  have h := velocity_test_word (w.state t).2 (a,i) φ
  dsimp only at h
  rw [h,← mul_assoc,← mul_pow]
  simp

theorem BoundedLimit.uRhs_pair (a : Fin (k+2) → Fin n) (i : Fin n) (φ : Test n) (t : ℝ) :
    w.rowRhs (w.uRow a i) (w.uSource a i) φ t = (-1:ℝ)^(k+2) *
      tested (iteratedPartialDerivTest (List.ofFn a) φ) (p.accCoord i) t := by
  rw [← w.acc_pair,BoundedLimit.rowRhs,BoundedLimit.uRow,BoundedLimit.topU,vProject_eq,
    w.field_eq]
  exact velocity_pair (Nat.succ_pos k) (orderBound hk) (w.state t).2 (w.forceU t) (a,i) φ

theorem BoundedLimit.uEquation (hp : NonnegativeData Z) (a : Fin (k+2) → Fin n) (i : Fin n) :
    ∃ K, w.RowEquation (w.uRow a i) K := by
  obtain ⟨B,hB⟩ := w.uSource_cap a i
  apply w.equation_of_transport (f:=w.uRow a i) (fun t =>
    ((vProject i).le_opNorm (w.topU a t)).trans
      (mul_le_mul_of_nonneg_left (w.topU_bound a t) (vProject i).opNorm_nonneg)) hB
  · intro φ
    rw [show w.rowRhs (w.uRow a i) (w.uSource a i) φ = _ from funext (w.uRhs_pair a i φ)]
    exact continuous_const.mul (tested_cont _ (p.accCoord_cont hp i))
  · intro φ t ht
    simp only [w.uRow_pair,w.uRhs_pair]
    exact (p.velTest_deriv hp i _ ht).const_mul _

theorem BoundedLimit.full_velocity_continuous (hp : NonnegativeData Z) :
    Continuous (fun t : Icc (0:ℝ) b.T => (w.W t).2) := by
  have he (t : Icc (0:ℝ) b.T) : w.state t = w.W t := by
    unfold BoundedLimit.state
    rw [projIcc_val]
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · have h := w.velocity_continuous.comp (continuous_subtype_val (p:=fun t => t ∈ Icc (0:ℝ) b.T))
    simp only [Function.comp_def,he] at h
    exact h
  · apply continuous_pi
    intro a
    have h := w.strong_top (w.uEquation hp) a
    simp only [BoundedLimit.topU,he] at h
    exact h

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.uRow_pair
#print axioms EAS.Mild.BoundedLimit.uRhs_pair
#print axioms EAS.Mild.BoundedLimit.uEquation
#print axioms EAS.Mild.BoundedLimit.full_velocity_continuous

