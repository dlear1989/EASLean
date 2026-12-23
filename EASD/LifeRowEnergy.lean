import EASD.LifeSmoothEnergy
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

theorem BoundedLimit.row_growth {f q : ℝ → Row2 n} {M G : ℝ} {g : ℝ → ℝ}
    (hf : ∀ s, ‖f s‖ ≤ M) (hq : ∀ s, ‖q s‖ ≤ G)
    (hw : Continuous fun s => toWeakSpace ℝ _ (f s))
    (hc : ∀ φ, Continuous (w.rowRhs f q φ))
    (hder : ∀ φ, ∀ s ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun r => rowTest φ (f r)) (w.rowRhs f q φ s) s)
    (hg : Continuous g) (ht : t ∈ Icc (0:ℝ) b.T)
    (hr : ∀ s ∈ Ioo (0:ℝ) t, ∀ ε : ℝ, ∀ he : 0 < ε,
      2 * ((‖w.comm ε he f s‖ + ‖q s‖) * ‖f s‖ +
        1/2 * diagSum (w.field s) * ‖f s‖^2) ≤ g s) :
    ‖f t‖^2 ≤ ‖f 0‖^2 + accum g t := by
  let e (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have htend : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl (s) : Tendsto (fun j => ‖smoothRow μ (he j) f s‖^2) atTop (𝓝 (‖f s‖^2)) :=
    (tendsto_mollifierRowCLM μ e he htend (f s)).norm.pow 2
  refine le_of_tendsto_of_tendsto (hl t) ((hl 0).add_const _) (Eventually.of_forall ?_)
  intro j
  obtain ⟨B,hB⟩ := w.comm_bound hf
  obtain ⟨R,hR⟩ := w.drift_bounded (he j) hf
  have hdif (s) : ‖w.rowRate (he j) f q s - w.smoothDrift (he j) f s‖ ≤
      ‖w.comm _ (he j) f s‖ + ‖q s‖ := by
    rw [w.rowRate_diff]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mollifierRowCLM_apply_le μ _ _))
  have hb (s) : ‖w.rowRate (he j) f q s‖ ≤ B+G+R :=
    (norm_le_norm_sub_add _ _).trans
      (add_le_add ((hdif s).trans (add_le_add (hB _ _ s) (hq s))) (hR s))
  refine w.smooth_growth (he j) hw hb ?_ ?_ hg ht ?_
  · intro φ
    simp_rw [w.rowRate_pair]
    exact hc _
  · intro φ s hs
    simp only [smoothRow,rowTest_smooth,w.rowRate_pair]
    exact hder _ s hs
  · intro s hs
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (hdif s) (norm_nonneg _)) le_rfl)
      (by norm_num : (0:ℝ) ≤ 2)) (hr s hs _ (he j))

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.row_growth

