import EASD.ViscousDensityBound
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

omit [NeZero n] in
theorem closed_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (f g : ℝ → X) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt f (g s) s)
    (ht : t ∈ Icc (0:ℝ) T) : HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have hh := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have he (r) (hr : r ∈ Icc (0:ℝ) T) := sub_eq_iff_eq_add.mp (pathD_integral f g hf hg hd hr)
  exact (hh.add_const (f 0)).hasDerivWithinAt.congr he (he t ht)

theorem viscous_closed_rate (Z : StateSpace n (k+1))
    (hu : Viscous hk hs hd hε hT (mollifyState μ hδ Z) u)
    (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (curve hT u)
      (curve hT (ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u) t) (Icc 0 T) t :=
  @closed_rate t T (StateSpace n (k+1)) _ (stateNormed n (k+1)) _ _ _
    (curve_continuous hT u) (curve_continuous hT _)
    (fun _ h => mollified_rate hT (orderBound hk) (Nat.succ_pos k) hs hd hε μ hδ Z hu h) ht

end
end EAS.Mild
#print axioms EAS.Mild.closed_rate
#print axioms EAS.Mild.viscous_closed_rate

