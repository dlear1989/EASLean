import EASD.ViscousTestEquation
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

theorem LocalExtraction.vanishing_density :
    JointLimit (fun j z => b.e (p.φ j) * b.rho (p.φ j) z) (fun _ => (0:ℝ)) := by
  have he : JointLimit (fun j (_ : Slab n b.T) => b.e (p.φ j)) (fun _ => (0:ℝ)) :=
    joint_const p.viscosity
  have hr : JointLimit (fun j => b.rho (p.φ j)) p.rho := p.joint_rho [] (by simp)
  simpa only [zero_mul] using he.combine hr (· * ·) (by exact continuous_fst.mul continuous_snd)

theorem LocalExtraction.test_rate_limit {ζ : Pt n → ℝ} (hz : ContDiff ℝ 2 ζ)
    (hc : HasCompactSupport ζ) :
    TendstoUniformlyOn (fun j => b.testRate (p.φ j) ζ)
      (tested ζ (liftSlab b.ht.le (transportR p.rho p.velocity))) atTop (Ioo 0 b.T) := by
  have hl : Continuous (PDE.laplacian ζ) := by
    have hh : PDE.laplacian ζ = Laplacian.laplacian ζ :=
      funext fun _ => hz.contDiffAt.coordinate_laplacian_eq_laplacian
    rw [hh]
    exact (hz.laplacian (k:=0) (by norm_num)).continuous
  have ha := test_uniform b.ht.le p.vanishing_density
    (fun j s => continuous_const.mul (eval_spatial (b.rep (p.φ j)).smoothR s).continuous)
    hl hc.coordinate_laplacian
  have hb := test_uniform b.ht.le p.transport_limit
    (fun j s => (b.transport_cont (p.φ j)).comp
      (show Continuous (fun x : Pt n => (x,s)) from continuous_id.prodMk continuous_const))
    hz.continuous hc
  have he : tested (PDE.laplacian ζ) (liftSlab b.ht.le (fun _ : Slab n b.T => (0:ℝ))) = 0 := by
    funext s
    simp [tested,liftSlab]
  have hh := ha.add hb
  rw [he,zero_add] at hh
  exact hh

theorem LocalExtraction.tested_limit {ζ : Pt n → ℝ} (hz : ContDiff ℝ 2 ζ)
    (hc : HasCompactSupport ζ) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (tested ζ (liftSlab b.ht.le p.rho))
      (tested ζ (liftSlab b.ht.le (transportR p.rho p.velocity)) t) t := by
  have hr : JointLimit (fun j => b.rho (p.φ j)) p.rho := p.joint_rho [] (by simp)
  have hh := test_uniform b.ht.le hr
    (fun j s => (eval_spatial (b.rep (p.φ j)).smoothR s).continuous) hz.continuous hc
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (p.test_rate_limit hz hc)
    (Eventually.of_forall fun j _ h => b.test_equation (p.φ j) hz hc h)
    (fun _ h => hh.tendsto_at h) ht

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.vanishing_density
#print axioms EAS.Mild.LocalExtraction.test_rate_limit
#print axioms EAS.Mild.LocalExtraction.tested_limit

