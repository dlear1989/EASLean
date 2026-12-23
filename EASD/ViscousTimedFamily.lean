import EASD.ViscousTimeBounds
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

structure TimedFamily (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n) (Z : StateSpace n (k+1)) where
  T : ℝ
  ht : 0 < T
  e : ℕ → ℝ
  tend : Tendsto e atTop (𝓝 0)
  pos : ∀ j, 0 < e j
  small : ∀ j, e j ≤ 1
  U : ℕ → Path (StateSpace n (k+1)) T
  solves : ∀ j, Viscous hk hs hd (pos j) ht.le (mollifyState μ (pos j) Z) (U j)
  size : ∀ j s, initialSize (U j s) ≤ 2*initialSize Z
  bound : ∀ j, ‖U j‖ ≤ (1+n:ℝ)*(2*initialSize Z)
  C : ℝ
  nonneg : 0 ≤ C
  time : ∀ j, TimeBounds ht.le (U j)
    (ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ (e j) (U j)) C

theorem timed_family (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    Nonempty (TimedFamily hk hs hd μ Z) := by
  obtain ⟨T,ht,e,he,hp',U,hU⟩ := vanishing_family hk hs hd μ Z hp
  have ha := zero_le_one.trans (initial_one Z)
  obtain ⟨C,hC,h⟩ := uniform_time_bounds hk hs hd μ ((1+n:ℝ)*(2*initialSize Z)) (by positivity)
  exact ⟨⟨T,ht,e,he,hp',fun j => (hU j).1,U,fun j => (hU j).2.1,fun j => (hU j).2.2.1,
    fun j => (hU j).2.2.2,C,hC,fun j =>
      h ht.le (hp' j) (hp' j) Z (hU j).2.1 (hU j).2.2.2 (hU j).1⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.timed_family

