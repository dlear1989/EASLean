import EASD.LifeFieldCap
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

def commFactor (μ : Mollifier n) (L : ℝ) :=
  ∑ j : Fin n, ((n:ℝ)*(∫ x, ‖x‖ * ‖PDE.partialDeriv j μ.ρ x‖)+1) *
    ((Fintype.card (DerivIndex n 1):ℝ)*L)

omit [NeZero n] in
theorem commFactor_pos {L : ℝ} (hl : 0 ≤ L) : 0 ≤ commFactor μ L := by
  apply Finset.sum_nonneg
  intro j _
  have hn : 0 ≤ ∫ x, ‖x‖ * ‖PDE.partialDeriv j μ.ρ x‖ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  positivity

theorem BoundedLimit.comm_local {L : ℝ} (t : ℝ)
    (hl : coefficientSize hk (w.state t) ≤ L)
    (he : 0 < ε) (f : ℝ → Row2 n) :
    ‖w.comm ε he f t‖ ≤ commFactor μ L * ‖f t‖ := by
  have hh : w.comm ε he f t = ∑ j : Fin n,
      mollifierTransportCommutatorCLM μ he (w.field t j) j (f t) := by
    simp only [BoundedLimit.comm,velocityTransportCommutator,sum_apply,
      BoundedLimit.field,BoundedLimit.coeff]
  rw [hh,commFactor,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hn : 0 ≤ ∫ x, ‖x‖ * ‖PDE.partialDeriv j μ.ρ x‖ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (transportCommutator_bound_by_W1 μ he (w.field t j) j (f t)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (w.field_cap t hl j) (by positivity)) (norm_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.commFactor_pos
#print axioms EAS.Mild.BoundedLimit.comm_local

