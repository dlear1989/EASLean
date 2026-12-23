import EASD.StrongEnergyLimit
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

def rowDrift (A : Fin n → W^{1,∞}(ℝ^n)) (V : W^{1,2}(ℝ^n)) : Row2 n :=
  -(∑ j : Fin n, (A j).val (baseIndex n 1) • V.val (singleDerivIndex n j))

def diagSum (A : Fin n → W^{1,∞}(ℝ^n)) :=
  ∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖

omit [NeZero n] in
theorem abs_drift (A : Fin n → W^{1,∞}(ℝ^n)) (V : W^{1,2}(ℝ^n)) :
    |⟪rowDrift A V, V.val (baseIndex n 1)⟫_ℝ| ≤
      (1/2 : ℝ) * diagSum A * ‖V.val (baseIndex n 1)‖ ^ 2 := by
  have hn : rowDrift (-A) V = -rowDrift A V := by
    simp [rowDrift,Finset.sum_neg_distrib]
  have he : diagSum (-A) = diagSum A := by simp [diagSum]
  have h : ⟪rowDrift (-A) V,V.val (baseIndex n 1)⟫_ℝ ≤
      (1/2 : ℝ) * diagSum (-A) * ‖V.val (baseIndex n 1)‖ ^ 2 := density_transport_energy_le _ _
  rw [hn,he,inner_neg_left] at h
  exact abs_le.mpr ⟨neg_le.mp h, density_transport_energy_le A V⟩

def BoundedLimit.field (t : ℝ) := fun i => w.coeff i t

theorem BoundedLimit.diag_bound : ∃ B : ℝ≥0, ∀ t, diagSum (w.field t) ≤ B := by
  choose B hB using w.coeff_cap
  refine ⟨∑ i, B i, fun t => ?_⟩
  rw [NNReal.coe_sum]
  exact Finset.sum_le_sum fun i _ =>
    (Finset.single_le_sum (f:=fun j => ‖(w.coeff i t).val (singleDerivIndex n j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hB i t)

omit [NeZero n] in
theorem abs_row_energy (A : Fin n → W^{1,∞}(ℝ^n)) (V : W^{1,2}(ℝ^n))
    (d : Row2 n) {B M K : ℝ} (ha : diagSum A ≤ B)
    (hv : ‖V.val (baseIndex n 1)‖ ≤ M) (hd : ‖d - rowDrift A V‖ ≤ K) :
    |2 * ⟪d,V.val (baseIndex n 1)⟫_ℝ| ≤ 2 * (K * M + 1/2 * B * M ^ 2) := by
  let z := V.val (baseIndex n 1)
  have he : ⟪d,z⟫_ℝ = ⟪d - rowDrift A V,z⟫_ℝ + ⟪rowDrift A V,z⟫_ℝ := by
    rw [inner_sub_left,sub_add_cancel]
  change |2 * ⟪d,z⟫_ℝ| ≤ _
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hd hv (norm_nonneg _)
      ((norm_nonneg _).trans hd))
  · apply (abs_drift A V).trans
    have hB := (show 0 ≤ diagSum A by unfold diagSum; positivity).trans ha
    exact mul_le_mul (by gcongr) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (sq_nonneg _) (by positivity)

end
end EAS.Mild
#print axioms EAS.Mild.abs_drift
#print axioms EAS.Mild.BoundedLimit.diag_bound
#print axioms EAS.Mild.abs_row_energy

