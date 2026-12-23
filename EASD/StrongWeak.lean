import PDE.Analysis.MeasureTheory.StronglyMeasurable.Weak
import PDE.Analysis.WeakCompactness.Identification
import EASD.StrongFriedrichs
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

open PDE.Analysis.WeakCompactness TopologicalSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem weak_by_tests {I : Type*} (test : I → H →L[ℝ] ℝ)
    (hi : Function.Injective (fun x : H => fun i => test i x))
    (u : ℝ → H) {M : ℝ} (hb : ∀ t, ‖u t‖ ≤ M)
    (hc : ∀ i, Continuous fun t => test i (u t)) :
    Continuous (fun t => toWeakSpace ℝ H (u t)) := by
  have h : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hb j
  exact continuous_iff_continuousAt.mpr fun x =>
    tendsto_of_separating_functionals_of_reflexive PDE.Analysis.inclusionInDoubleDual_surjective
      test hi u (u x) h (fun i => (hc i).tendsto x)

omit [CompleteSpace H] in
theorem mem_time_weak [SeparableSpace H] (u : ℝ → H) {M : ℝ} (hb : ∀ t, ‖u t‖ ≤ M)
    (hc : Continuous (fun t => toWeakSpace ℝ H (u t))) (T : ℝ) :
    MemLp u 1 (timeMeasure T) := by
  unfold timeMeasure
  exact MemLp.of_bound (aestronglyMeasurable_of_continuous_weakSpace hc _) M
    (Eventually.of_forall hb)

end
end EAS.Mild
#print axioms EAS.Mild.weak_by_tests
#print axioms EAS.Mild.mem_time_weak

