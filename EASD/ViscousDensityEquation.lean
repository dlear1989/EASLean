import EASD.ViscousContinuityTerm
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

open scoped Laplacian

def TimedFamily.changeR (j : ℕ) (z : Slab n b.T) :=
  b.e j * diffusionR (b.rho j) z + transportR (b.rho j) (b.vel j) z

theorem TimedFamily.changeR_cont (j : ℕ) : Continuous (b.changeR j) :=
  (continuous_const.mul (b.diffusion_cont j)).add (b.transport_cont j)

theorem TimedFamily.rho_derivative (j : ℕ) (x : Pt n) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (fun s => liftSlab b.ht.le (b.rho j) s x)
      (liftSlab b.ht.le (b.changeR j) t x) t := by
  let z := slabAt b.ht.le x t
  have hh := point_density b.ht.le (orderBound hk) (Nat.succ_pos k) hs hd
    (b.pos j) μ (b.pos j) Z (b.solves j) (b.rep j) ht x
  let f := (b.rep j).rho b.ht.le t
  let v := (b.rep j).vel b.ht.le t
  have hc : ContDiffAt ℝ 2 f x :=
    ((eval_spatial (b.rep j).smoothR z.2).of_le (by simp)).contDiffAt
  have he : densityScalarEvolution (b.e j) f v (PDE.divergence v) x = b.changeR j z := by
    change _ = b.e j * PDE.laplacian f x +
      (-(∑ i : Fin n, v x i * PDE.partialDeriv i f x) - f x * PDE.divergence v x)
    rw [densityScalarEvolution,← hc.coordinate_laplacian_eq_laplacian,
      fderiv_apply_eq_sum_smul_partialDeriv]
    simp only [smul_eq_mul]
    ring
  change HasDerivAt _ (b.changeR j z) t
  rw [← he]
  exact hh

omit [NeZero n] in
theorem test_lap {ζ f : Pt n → ℝ} (hz : ContDiff ℝ 2 ζ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport ζ) :
    (∫ x, ζ x * PDE.laplacian f x) = ∫ x, PDE.laplacian ζ x * f x := by
  have hh := density_cutoff_laplacian_by_parts hz hf hc
  have he : PDE.laplacian ζ = Δ ζ := funext fun _ => hz.contDiffAt.coordinate_laplacian_eq_laplacian
  have ha : PDE.laplacian f = Δ f := funext fun _ => hf.contDiffAt.coordinate_laplacian_eq_laplacian
  rw [ha,he,hh]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.changeR_cont
#print axioms EAS.Mild.TimedFamily.rho_derivative
#print axioms EAS.Mild.test_lap

