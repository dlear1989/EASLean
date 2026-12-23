import EASD.StrongPrimitiveEnergy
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

theorem primitive_energy_lip (hc : Continuous (fun t => toWeakSpace ℝ H (d t))) (hb : ∀ t, ‖d t‖ ≤ M)
    (hp : ∀ t ∈ Icc (0:ℝ) T, f t - f 0 = ∫ r in (0:ℝ)..t, d r)
    (hT : 0 < T) (C : ℝ≥0) (he : ∀ t ∈ Ioo (0:ℝ) T, |2 * ⟪d t,f t⟫_ℝ| ≤ C) :
    LipschitzOnWith C (fun t => ‖f t‖ ^ 2) (Icc (0:ℝ) T) := by
  rw [← closure_Ioo hT.ne]
  apply LipschitzOnWith.closure
  · rw [closure_Ioo hT.ne]
    exact (primitive_cont hc hb hp).norm.pow 2
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (primitive_energy_deriv hc hb hp hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact he s hs) hy hx

omit [CompleteSpace H] [SeparableSpace H] in
theorem strong_by_energy (hf : Continuous (fun t => toWeakSpace ℝ H (f t)))
    (g : ℕ → ℝ → H) (hg : ∀ t, Tendsto (fun j => g j t) atTop (𝓝 (f t)))
    (C : ℝ≥0) (hl : ∀ j, LipschitzOnWith C (fun t => ‖g j t‖ ^ 2) (Icc (0:ℝ) T)) :
    ContinuousOn f (Icc (0:ℝ) T) := by
  have he : LipschitzOnWith C (fun t => ‖f t‖ ^ 2) (Icc (0:ℝ) T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto (((hg x).norm.pow 2).dist ((hg y).norm.pow 2))
      (Eventually.of_forall fun j => (hl j).dist_le_mul x hx y hy)
  have hn : ContinuousOn (fun t => ‖f t‖) (Icc (0:ℝ) T) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using he.continuousOn.sqrt
  intro t ht
  exact tendsto_strong_of_norm ((hf.tendsto t).mono_left nhdsWithin_le_nhds) (hn t ht)

end
end EAS.Mild
#print axioms EAS.Mild.primitive_energy_lip
#print axioms EAS.Mild.strong_by_energy

