import EASD.StrongTransport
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

theorem BoundedLimit.comm_bound {f : ℝ → Row2 n} {M : ℝ} (hf : ∀ t, ‖f t‖ ≤ M) :
    ∃ B : ℝ, ∀ ε : ℝ, ∀ he : 0 < ε, ∀ t, ‖w.comm ε he f t‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := velocityTransportCommutator_bound μ (velocityExponent (orderBound hk))
  have hz : 0 ≤ limitCap Z := (norm_nonneg _).trans (w.bound ⟨0,left_mem_Icc.mpr b.ht.le⟩)
  refine ⟨C * limitCap Z * M,fun ε he t => ?_⟩
  apply (h ε he (w.state t).2 (f t)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_snd_le (w.state t)).trans (w.bound _)) hC)
    (hf t) (norm_nonneg _) (mul_nonneg hC hz)

def BoundedLimit.rowRhs (f g : ℝ → Row2 n) (φ : Test n) (t : ℝ) :=
  transportPair (w.field t) (f t) φ + rowTest φ (g t)

def BoundedLimit.rowRate {ε : ℝ} (he : 0 < ε) (f g : ℝ → Row2 n) (t : ℝ) :=
  smoothTransport μ he (w.field t) (f t) + smoothRow μ he g t

theorem BoundedLimit.rowRate_pair (he : 0 < ε) (f g : ℝ → Row2 n) (φ : Test n) (t : ℝ) :
    rowTest φ (w.rowRate he f g t) = w.rowRhs f g (adjTest μ he φ) t := by
  unfold BoundedLimit.rowRate BoundedLimit.rowRhs smoothRow
  rw [map_add,smoothTransport_pair,rowTest_smooth]

theorem BoundedLimit.rowRate_diff (he : 0 < ε) (f g : ℝ → Row2 n) (t : ℝ) :
    w.rowRate he f g t - w.smoothDrift he f t = w.comm ε he f t + smoothRow μ he g t := by
  have hh : w.comm ε he f t = ∑ j : Fin n,
      mollifierTransportCommutatorCLM μ he (w.field t j) j (f t) := by
    simp only [BoundedLimit.comm,velocityTransportCommutator,sum_apply,
      BoundedLimit.field,BoundedLimit.coeff]
  rw [hh]
  unfold BoundedLimit.rowRate smoothTransport BoundedLimit.smoothDrift
  abel

theorem BoundedLimit.equation_of_transport {f g : ℝ → Row2 n} {M G : ℝ}
    (hf : ∀ t, ‖f t‖ ≤ M) (hg : ∀ t, ‖g t‖ ≤ G)
    (hc : ∀ φ, Continuous (w.rowRhs f g φ))
    (hd : ∀ φ, ∀ t ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun s => rowTest φ (f s)) (w.rowRhs f g φ t) t) :
    ∃ K, w.RowEquation f K := by
  obtain ⟨B,hB⟩ := w.comm_bound hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 one_pos 0)
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0)
  refine ⟨⟨B+G,add_nonneg hB0 hG⟩,fun ε he => ⟨w.rowRate he f g,?_,?_,?_⟩⟩
  · intro t
    rw [w.rowRate_diff]
    exact (norm_add_le _ _).trans (add_le_add (hB ε he t)
      ((norm_mollifierRowCLM_apply_le μ he (g t)).trans (hg t)))
  · intro φ
    simp_rw [w.rowRate_pair]
    exact hc _
  · intro φ t ht
    simp only [smoothRow,rowTest_smooth,w.rowRate_pair]
    exact hd _ t ht

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.comm_bound
#print axioms EAS.Mild.BoundedLimit.rowRate_pair
#print axioms EAS.Mild.BoundedLimit.rowRate_diff
#print axioms EAS.Mild.BoundedLimit.equation_of_transport

