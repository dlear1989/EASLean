import EASD.StrongCoefficient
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

abbrev Row2 (n : ℕ) := DerivLp n 2 univ
def timeMeasure (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

def BoundedLimit.comm (ε : ℝ) (he : 0 < ε) (f : ℝ → Row2 n) (t : ℝ) :=
  velocityTransportCommutator μ (velocityExponent (orderBound hk)) he (w.state t).2 (f t)

theorem BoundedLimit.friedrichs {f : ℝ → Row2 n} (hf : MemLp f 1 (timeMeasure b.T))
    (e : ℕ → ℝ) (he : ∀ j, 0 < e j) (ht : Tendsto e atTop (𝓝 0)) :
    (∀ j, MemLp (w.comm (e j) (he j) f) 1 (timeMeasure b.T)) ∧
    Tendsto (fun j => eLpNorm (w.comm (e j) (he j) f) 1 (timeMeasure b.T)) atTop (𝓝 0) := by
  let R := fun j i t => mollifierTransportCommutatorCLM μ (he j) (w.coeff i t) i (f t)
  have heq (j) : w.comm (e j) (he j) f = ∑ i, R j i := by
    funext t
    simp only [BoundedLimit.comm,velocityTransportCommutator,sum_apply,Finset.sum_apply,R,
      BoundedLimit.coeff]
  have hr (j i) : MemLp (R j i) 1 (timeMeasure b.T) := by
    obtain ⟨B,hB⟩ := w.coeff_cap i
    exact memLp_mollifierTransportCommutatorCLM μ (he j) b.ht.le (w.coeff i)
      (w.coeff_cont i).continuousOn i B (fun t _ =>
        (Finset.single_le_sum (f:=fun l => ‖(w.coeff i t).val (singleDerivIndex n l)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hB t)) hf
  have hc (i) : Tendsto (fun j => eLpNorm (R j i) 1 (timeMeasure b.T)) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := w.coeff_cap i
    exact tendsto_eLpNorm_mollifierTransportCommutatorCLM μ e he ht b.ht.le (w.coeff i)
      (w.coeff_cont i).continuousOn B (fun t _ => hB t) i le_rfl (by norm_num) hf
  simp_rw [heq]
  constructor
  · intro j
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hr j i)
  have hu := tendsto_finsetSum Finset.univ (fun i _ => hc i)
  simp only [Finset.sum_const_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) (fun _ => eLpNorm_sum_le le_rfl)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.friedrichs

