import PDE.Spaces.Sobolev.Approximation.Mollification.BochnerConsistency
import EASD.StrongSmoothEnergy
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

omit [NeZero n] in
theorem drift_norm (A : Fin n → W^{1,∞}(ℝ^n)) (V : W^{1,2}(ℝ^n))
    (a : Fin n → ℝ) (ha : ∀ i, ‖A i‖ ≤ a i) {c : ℝ} (hv : ‖V‖ ≤ c) :
    ‖rowDrift A V‖ ≤ ∑ i, a i * c := by
  unfold rowDrift
  rw [norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (Lp.norm_smul_le _ _).trans (mul_le_mul
    ((wkpCoordinateCLM_norm_le (baseIndex n 1) (A i)).trans (ha i))
    ((wkpCoordinateCLM_norm_le (singleDerivIndex n i) V).trans hv)
    (norm_nonneg _) ((norm_nonneg _).trans (ha i)))

theorem BoundedLimit.field_bound : ∃ a : Fin n → ℝ, ∀ t i, ‖w.field t i‖ ≤ a i := by
  let L := velocityComponentW1CLM (velocityExponent (orderBound hk))
  refine ⟨fun i => ‖L i‖ * limitCap Z,fun t i => ?_⟩
  exact ((L i).le_opNorm (w.state t).2).trans (mul_le_mul_of_nonneg_left
    ((norm_snd_le (w.state t)).trans (w.bound _)) (L i).opNorm_nonneg)

theorem BoundedLimit.drift_bounded {f : ℝ → Row2 n} {M : ℝ}
    (he : 0 < ε) (hf : ∀ t, ‖f t‖ ≤ M) :
    ∃ R : ℝ, ∀ t, ‖w.smoothDrift he f t‖ ≤ R := by
  obtain ⟨a,ha⟩ := w.field_bound
  let J := mollifierH1CLM μ he
  refine ⟨∑ i, a i * (‖J‖ * M),fun t => drift_norm (w.field t) (J (f t)) a (ha t) ?_⟩
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf _) J.opNorm_nonneg)

def BoundedLimit.RowEquation (f : ℝ → Row2 n) (K : ℝ≥0) : Prop :=
  ∀ ε : ℝ, ∀ he : 0 < ε, ∃ d : ℝ → Row2 n,
    (∀ t, ‖d t - w.smoothDrift he f t‖ ≤ K) ∧
    (∀ φ, Continuous fun t => rowTest φ (d t)) ∧
    ∀ φ, ∀ t ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun s => rowTest φ (smoothRow μ he f s)) (rowTest φ (d t)) t

theorem BoundedLimit.strong_row {f : ℝ → Row2 n} {M : ℝ} {K : ℝ≥0}
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : Continuous fun t => toWeakSpace ℝ _ (f t))
    (h : w.RowEquation f K) : ContinuousOn f (Icc (0:ℝ) b.T) := by
  obtain ⟨B,hB⟩ := w.diag_bound
  let e (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have he (j) : 0 < e j := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
  apply strong_by_energy hw (fun j => smoothRow μ (he j) f)
    (fun t => tendsto_mollifierRowCLM μ e he ht (f t))
    ⟨2 * ((K:ℝ) * M + 1/2 * B * M^2),by positivity⟩
  intro j
  obtain ⟨d,hr,hc,hd⟩ := h _ (he j)
  obtain ⟨R,hR⟩ := w.drift_bounded (he j) hf
  have hb (t) : ‖d t‖ ≤ K + R := by
    exact (norm_le_norm_sub_add (d t) (w.smoothDrift (he j) f t)).trans (add_le_add (hr t) (hR t))
  exact w.smooth_energy (M:=⟨M,hM⟩) (he j) hB hf hw hr hb hc hd

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.drift_bounded
#print axioms EAS.Mild.BoundedLimit.strong_row
#print axioms EAS.Mild.drift_norm
#print axioms EAS.Mild.BoundedLimit.field_bound

