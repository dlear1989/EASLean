import EASD.StrongDQBound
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

open scoped Gradient
include w
theorem BoundedLimit.velocity_DQ_bounds :
    ∃ A : ℝ≥0, ∀ t x,
      ‖fderiv ℝ (liftSlab b.ht.le p.velocity t) x‖ ≤ A ∧
      ‖iteratedFDeriv ℝ 2 (liftSlab b.ht.le p.velocity t) x‖ ≤ A := by
  obtain ⟨H,hH,h⟩ := velocity_derivative_bounds hk
  let M := limitCap Z
  have hM : 0 ≤ M := (norm_nonneg _).trans (w.rH_bound 0)
  let L := Real.sqrt (Fintype.card (Fin (k+2) → Fin n) : ℝ) * M
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨H * (M + L),by positivity⟩,fun t x => ?_⟩
  let s := projIcc 0 b.T b.ht.le t
  let U := (w.W s).2
  have hu : ‖U‖ ≤ M := (norm_snd_le _).trans (w.bound s)
  have he : topWordEnergy U ≤ L := topWordEnergy_le_uniform U hM
    (fun a => (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans hu))
  have hb := mul_le_mul_of_nonneg_left (add_le_add ((norm_fst_le U.val).trans hu) he) hH
  have hx := h U _ (p.regular_velocity s) (w.velocity s) x
  exact ⟨hx.1.trans hb,hx.2.trans hb⟩

theorem BoundedLimit.dq_lipschitz :
    ∃ A B : ℝ≥0, ∀ t, LipschitzWith A (liftSlab b.ht.le p.velocity t) ∧
      LipschitzWith B (PDE.divergence (liftSlab b.ht.le p.velocity t)) := by
  obtain ⟨A,hA⟩ := w.velocity_DQ_bounds
  refine ⟨A,⟨(n:ℝ)*A,by positivity⟩,fun t => ?_⟩
  let u := liftSlab b.ht.le p.velocity t
  have hu : ContDiff ℝ 2 u := p.regular_velocity (projIcc 0 b.T b.ht.le t)
  constructor
  · exact lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable (by norm_num))
      (fun x => (hA t x).1)
  · have hd : Differentiable ℝ (PDE.divergence u) :=
      fun x => (density_velocity_divergence_contDiffAt hu.contDiffAt).differentiableAt_one
    apply lipschitzWith_of_nnNorm_fderiv_le hd
    intro x
    change ‖fderiv ℝ (PDE.divergence u) x‖ ≤ (n:ℝ)*A
    rw [← toDual_gradient (𝕜 := ℝ), (InnerProductSpace.toDual ℝ (Pt n)).norm_map]
    exact (density_gradient_divergence_bound hu.contDiffAt).trans
      (mul_le_mul_of_nonneg_left (hA t x).2 (Nat.cast_nonneg _))

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.velocity_DQ_bounds
#print axioms EAS.Mild.BoundedLimit.dq_lipschitz

