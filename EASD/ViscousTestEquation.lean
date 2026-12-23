import EASD.ViscousDensityEquation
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

def TimedFamily.testRate (j : ℕ) (ζ : Pt n → ℝ) (s : ℝ) :=
  tested (PDE.laplacian ζ) (liftSlab b.ht.le (fun z => b.e j * b.rho j z)) s +
  tested ζ (liftSlab b.ht.le (transportR (b.rho j) (b.vel j))) s

omit [NeZero n] in
theorem test_change {ζ f g : Pt n → ℝ} (hz : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ)
    (hf : ContDiff ℝ 2 f) (ha : Continuous (PDE.laplacian f)) (hg : Continuous g) (e : ℝ) :
    (∫ x, ζ x * (e * PDE.laplacian f x + g x)) =
      (∫ x, PDE.laplacian ζ x * (e * f x)) + ∫ x, ζ x * g x := by
    have hu (x) : ζ x * (e * PDE.laplacian f x + g x) =
        e * (ζ x * PDE.laplacian f x) + ζ x * g x := by ring
    simp_rw [hu,show ∀ x, PDE.laplacian ζ x * (e * f x) = e * (PDE.laplacian ζ x * f x) from
      fun x => mul_left_comm _ _ _]
    rw [integral_add ((density_cutoff_mul_integrable hz.continuous ha hc).const_mul _)
      (density_cutoff_mul_integrable hz.continuous hg hc),integral_const_mul,
      test_lap hz hf hc,integral_const_mul]

omit [NeZero n] in
theorem test_abstract {ζ : Pt n → ℝ} (hz : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ)
    (ht : t ∈ Ioo (0:ℝ) T) (f g : Slab n T → ℝ) (e : ℝ)
    (hr : Continuous f) (hg : Continuous g) (ha : Continuous (diffusionR f))
    (hf : ∀ s, ContDiff ℝ 2 (fun x => f (x,s)))
    (hd : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun r => liftSlab hT f r x)
      (liftSlab hT (fun z => e * diffusionR f z + g z) s x) s) :
    HasDerivAt (tested ζ (liftSlab hT f))
      (tested (PDE.laplacian ζ) (liftSlab hT (fun z => e * f z)) t +
       tested ζ (liftSlab hT g) t) t := by
  let s := projIcc 0 T hT t
  have hp : Continuous (fun x : Pt n => (x,s)) := continuous_id.prodMk continuous_const
  have hh := test_change hz hc (hf s) (ha.comp hp) (hg.comp hp) e
  have hc' : Continuous (fun z => e * diffusionR f z + g z) :=
    (continuous_const.mul ha).add hg
  have hu := density_cutoff_hasDerivAt_integral (f:=liftSlab hT f)
    (D:=liftSlab hT (fun z => e * diffusionR f z + g z)) isOpen_Ioo hz.continuous hc
    (lift_cont hT hr).continuousOn (lift_cont hT hc').continuousOn hd ht
  exact hh ▸ (show HasDerivAt (tested ζ (liftSlab hT f))
    (∫ x, ζ x * (e * PDE.laplacian (fun y => f (y,s)) x + g (x,s))) t from hu)

theorem TimedFamily.test_equation (j : ℕ) {ζ : Pt n → ℝ}
    (hz : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (tested ζ (liftSlab b.ht.le (b.rho j))) (b.testRate j ζ t) t :=
  test_abstract b.ht.le hz hc ht (b.rho j) (transportR (b.rho j) (b.vel j)) (b.e j)
    ((b.rep j).joint []).1 (b.transport_cont j) (b.diffusion_cont j)
    (fun s => (eval_spatial (b.rep j).smoothR s).of_le (by simp))
    (fun _ hs x => b.rho_derivative j x hs)

end
end EAS.Mild
#print axioms EAS.Mild.test_change
#print axioms EAS.Mild.test_abstract
#print axioms EAS.Mild.TimedFamily.test_equation

