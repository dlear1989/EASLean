import EASD.StrongDrift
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

def rowTest (φ : Test n) : Row2 n →L[ℝ] ℝ :=
  (testPairing 2 φ).comp toVolume.toContinuousLinearMap

omit [NeZero n] in
theorem rowTest_inj : Function.Injective (fun x : Row2 n => fun φ => rowTest φ x) := by
  intro x y he
  exact (toVolume (n:=n) (p:=2) (F:=ℝ)).injective (test_ext fun φ => congrFun he φ)

def smoothRow (μ : Mollifier n) {ε : ℝ} (he : 0 < ε) (f : ℝ → Row2 n) (t : ℝ) :=
  mollifierRowCLM μ he (f t)

def BoundedLimit.smoothDrift {ε : ℝ} (he : 0 < ε) (f : ℝ → Row2 n) (t : ℝ) :=
  rowDrift (w.field t) (mollifierH1CLM μ he (f t))

theorem BoundedLimit.smooth_energy {f d : ℝ → Row2 n} {B M K : ℝ≥0}
    (he : 0 < ε) (ha : ∀ t, diagSum (w.field t) ≤ B)
    (hf : ∀ t, ‖f t‖ ≤ M) (hw : Continuous fun t => toWeakSpace ℝ _ (f t))
    (hr : ∀ t, ‖d t - w.smoothDrift he f t‖ ≤ K)
    {R : ℝ} (hb : ∀ t, ‖d t‖ ≤ R)
    (hc : ∀ φ, Continuous fun t => rowTest φ (d t))
    (hd : ∀ φ, ∀ t ∈ Ioo (0:ℝ) b.T,
      HasDerivAt (fun s => rowTest φ (smoothRow μ he f s)) (rowTest φ (d t)) t) :
    LipschitzOnWith ⟨2 * ((K:ℝ) * M + 1/2 * B * (M:ℝ)^2),by positivity⟩
      (fun t => ‖smoothRow μ he f t‖ ^ 2) (Icc (0:ℝ) b.T) := by
  have hu := weak_by_tests rowTest rowTest_inj d hb hc
  have hv : Continuous fun t => toWeakSpace ℝ _ (smoothRow μ he f t) :=
    (WeakSpace.map (mollifierRowCLM μ he)).continuous.comp hw
  apply primitive_energy_lip hu hb (fun _ ht => primitive_by_tests rowTest rowTest_inj hv hu hb hd ht)
    b.ht
  intro t _
  have hbase : (mollifierH1CLM μ he (f t)).val (baseIndex n 1) = smoothRow μ he f t :=
    mollifierH1CLM_base μ he (f t)
  rw [← hbase]
  apply abs_row_energy _ _ _ (ha t) _ (hr t)
  rw [hbase]
  exact (norm_mollifierRowCLM_apply_le μ he (f t)).trans (hf t)

end
end EAS.Mild
#print axioms EAS.Mild.rowTest_inj
#print axioms EAS.Mild.BoundedLimit.smooth_energy

