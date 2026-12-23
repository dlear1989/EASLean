import EASD.StrongVelocityWeak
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem energy_slope (f : ℝ → H) (s t : ℝ) :
    slope (fun r => ‖f r‖ ^ 2) s t =
      ⟪slope f s t, f t - f s⟫_ℝ + 2 * slope (fun r => ⟪f r,f s⟫_ℝ) s t := by
  simp only [slope_def_module,real_inner_smul_left,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (f s) (f t),smul_eq_mul]
  ring

theorem energy_deriv {f : ℝ → H} {d : H} {s : ℝ} {M : ℝ}
    (hc : ContinuousAt f s) (hb : ∀ᶠ t in 𝓝[≠] s, ‖slope f s t‖ ≤ M)
    (hd : HasDerivAt (fun t => ⟪f t,f s⟫_ℝ) ⟪d,f s⟫_ℝ s) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * ⟪d,f s⟫_ℝ) s := by
  have hz : Tendsto (fun t => ⟪slope f s t, f t - f s⟫_ℝ) (𝓝[≠] s) (𝓝 0) := by
    have hu : Tendsto (fun t => M * ‖f t - f s‖) (𝓝[≠] s) (𝓝 0) := by
      simpa using (((hc.tendsto.mono_left nhdsWithin_le_nhds).sub_const (f s)).norm.const_mul M :
        Tendsto _ (𝓝[≠] s) _)
    apply squeeze_zero_norm' _ hu
    filter_upwards [hb] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  rw [hasDerivAt_iff_tendsto_slope]
  simp_rw [show slope (fun r => ‖f r‖ ^ 2) s = _ from funext (energy_slope f s)]
  simpa only [zero_add] using hz.add ((hasDerivAt_iff_tendsto_slope.mp hd).const_mul 2)

end
end EAS.Mild
#print axioms EAS.Mild.energy_slope
#print axioms EAS.Mild.energy_deriv

