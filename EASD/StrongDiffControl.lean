import EASD.StrongCutLimit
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

include w in
theorem BoundedLimit.quot_transport (hp : NonnegativeData Z) :
    ∃ L C : ℝ, ∀ i : Fin n, ∀ h : ℝ, 0 < h →
      TransportOne b.T (p.quot i h) (p.quotRate i h) (liftSlab b.ht.le p.velocity)
        ‖Z.2.val.1‖ (limitCap Z) L C := by
  obtain ⟨A,hA⟩ := w.velocity_DQ_bounds
  obtain ⟨C,hC⟩ := w.dq_majorant
  refine ⟨n*A,C,fun i h hh => ?_⟩
  have hu (t : ℝ) : ContDiff ℝ 1 (liftSlab b.ht.le p.velocity t) :=
    (p.regular_velocity (projIcc 0 b.T b.ht.le t)).of_le (by norm_num)
  refine ⟨p.quot_cont i h,p.quotRate_cont i h,?_,hu,fun _ ht x => p.quot_deriv i h x ht,
    fun t x => p.speed_bound hp (projIcc 0 b.T b.ht.le t) x,?_,?_,?_⟩
  · intro t
    exact spatialDQ_reg i h (f:=liftSlab b.ht.le p.rho t)
      (p.density_limit.regular (projIcc 0 b.T b.ht.le t))
  · intro t x
    rw [density_divergence_eq_trace _ _ ((hu t).differentiable one_ne_zero x),Real.norm_eq_abs]
    exact (densityTraceCLM_bound _).trans (mul_le_mul_of_nonneg_left (hA t x).1
      (Nat.cast_nonneg _))
  · intro t
    have hr := density_L1_representative _ _ (w.rDiff_ae i h t)
    exact ⟨hr.1,hr.2.le.trans (w.rDiff_cap i hh.ne' t)⟩
  · intro t
    obtain ⟨G,hg,hb,he⟩ := hC i h hh t
    refine ⟨G,hg,hb,fun x => ?_⟩
    rw [p.quot_eq,add_sub_cancel_left]
    exact he x

theorem BoundedLimit.diff_control (hp : NonnegativeData Z) : w.DiffControl := by
  obtain ⟨L,C,ha⟩ := w.quot_transport hp
  obtain ⟨K,hK,hk⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  intro i
  refine ⟨Real.toNNReal (C+(2*L+K*‖Z.2.val.1‖)*limitCap Z),fun h hh => ?_⟩
  have he (t : ℝ) : ‖w.rDiff i h t‖ = ∫ x, ‖p.quot i h t x‖ :=
    (density_L1_representative _ _ (w.rDiff_ae i h t)).2.symm
  simp_rw [he]
  exact (ha i h hh).norm_lip b.ht hK hk

theorem BoundedLimit.strong_cont (hp : NonnegativeData Z) : Continuous w.W :=
  w.state_continuous hp (w.diff_control hp)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.quot_transport
#print axioms EAS.Mild.BoundedLimit.diff_control
#print axioms EAS.Mild.BoundedLimit.strong_cont

