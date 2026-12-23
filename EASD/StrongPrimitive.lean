import EASD.StrongEnergySlope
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
open TopologicalSpace PDE.Analysis.WeakCompactness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {f d : ℝ → H} {M : ℝ}

omit [CompleteSpace H] [SeparableSpace H] in
theorem weak_eval (hc : Continuous (fun t => toWeakSpace ℝ H (f t))) (L : H →L[ℝ] ℝ) :
    Continuous (fun t => L (f t)) :=
  continuous_iff_continuousAt.mpr fun t => tendsto_evaluation (hc.tendsto t) L

omit [CompleteSpace H] in
theorem weak_interval (hc : Continuous (fun t => toWeakSpace ℝ H (d t)))
    (hb : ∀ t, ‖d t‖ ≤ M) (s t : ℝ) : IntervalIntegrable d volume s t := by
  rw [intervalIntegrable_iff, uIoc]
  exact memLp_one_iff_integrable.mp (MemLp.of_bound
    (aestronglyMeasurable_of_continuous_weakSpace hc _) M (Eventually.of_forall hb))

theorem primitive_by_tests {I : Type*} (test : I → H →L[ℝ] ℝ)
    (hi : Function.Injective (fun x : H => fun i => test i x))
    (hf : Continuous (fun t => toWeakSpace ℝ H (f t)))
    (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hd : ∀ i, ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt (fun s => test i (f s)) (test i (d t)) t)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : f t - f 0 = ∫ s in (0:ℝ)..t, d s := by
  apply hi
  funext i
  dsimp only
  rw [map_sub, ← (test i).intervalIntegral_comp_comm (weak_interval hc hb 0 t)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (weak_eval hf (test i)).continuousOn (fun s hs => hd i s ⟨hs.1,hs.2.trans_le ht.2⟩)
    ((weak_eval hc (test i)).intervalIntegrable _ _)).symm

omit [CompleteSpace H] in
theorem primitive_lip (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ r in (0:ℝ)..t, d r)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    ‖f t - f s‖ ≤ M * |t-s| := by
  rw [← sub_sub_sub_cancel_right (f t) (f s) (f 0),hp t ht,hp s hs,
    intervalIntegral.integral_interval_sub_left (weak_interval hc hb 0 t) (weak_interval hc hb 0 s)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb x)

end
end EAS.Mild
#print axioms EAS.Mild.weak_eval
#print axioms EAS.Mild.weak_interval
#print axioms EAS.Mild.primitive_by_tests
#print axioms EAS.Mild.primitive_lip

