import Mathlib.MeasureTheory.Measure.SeparableMeasure
import EASD.StrongWeak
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

def BoundedLimit.rH (t : ℝ) := fullR n k (w.state t)

theorem BoundedLimit.rH_bound (t : ℝ) : ‖w.rH t‖ ≤ limitCap Z := by
  change ‖densityHGraphCLM (w.state t).1‖ ≤ _
  rw [norm_densityHGraph]
  exact (norm_fst_le _).trans ((norm_fst_le (w.state t)).trans (w.bound _))

theorem BoundedLimit.rH_weak (hp : NonnegativeData Z) :
    Continuous (fun t => toWeakSpace ℝ _ (w.rH t)) := by
  apply weak_by_tests (fun φ : Test n => (testPairing 2 φ).comp (hBase n (k+1))) _ _ w.rH_bound
  · intro φ
    have he (t : ℝ) : testPairing 2 φ (hBase n (k+1) (w.rH t)) =
        testPairing 1 φ (massClass (w.state t).1) := by
      rw [testPairing_apply,testPairing_apply]
      have ha : ⇑(hBase n (k+1) (w.rH t)) =ᵐ[volume] ⇑(massClass (w.state t).1) :=
        (toVolume_ae _).trans (mass_base _).symm
      exact integral_congr_ae (ha.mono fun _ hx => congrArg (_ • ·) hx)
    simp only [ContinuousLinearMap.comp_apply,he]
    exact (testPairing 1 φ).continuous.comp ((w.mass_continuous hp).comp continuous_projIcc)
  · intro x y he
    exact hBase_injective (test_ext fun φ => congrFun he φ)

def BoundedLimit.rRow (a : DerivIndex n (k+1)) (t : ℝ) : Row2 n := (w.rH t).val a

theorem BoundedLimit.rRow_weak (hp : NonnegativeData Z) (a : DerivIndex n (k+1)) :
    Continuous (fun t => toWeakSpace ℝ _ (w.rRow a t)) :=
  (WeakSpace.map (wkpCoordinateCLM a : W^{k+1,2}(ℝ^n) →L[ℝ] Row2 n)).continuous.comp (w.rH_weak hp)

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem BoundedLimit.rRow_mem (hp : NonnegativeData Z) (a : DerivIndex n (k+1)) :
    MemLp (w.rRow a) 1 (timeMeasure b.T) :=
  mem_time_weak _ (fun t => (wkpCoordinateCLM_norm_le a (w.rH t)).trans (w.rH_bound t))
    (w.rRow_weak hp a) _

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.rH_bound
#print axioms EAS.Mild.BoundedLimit.rH_weak
#print axioms EAS.Mild.BoundedLimit.rRow_weak
#print axioms EAS.Mild.BoundedLimit.rRow_mem

