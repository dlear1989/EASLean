import EASD.ViscousTransportLimit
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

def slabAt (hT : 0 ≤ T) (x : Pt n) (t : ℝ) : Slab n T := (x,projIcc 0 T hT t)

def TimedFamily.acceleration (j : ℕ) (z : Slab n b.T) :=
  b.e j • slabLap (b.vel j) z - slabAdv (b.vel j) z + slabForce σ (b.rho j) (b.vel j) z

def LocalExtraction.acceleration (z : Slab n b.T) :=
  -slabAdv p.velocity z + slabForce σ p.rho p.velocity z

theorem TimedFamily.velocity_equation (j : ℕ) (x : Pt n) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (fun s => b.vel j (slabAt b.ht.le x s))
      (b.acceleration j (slabAt b.ht.le x t)) t := by
  have hh := point_velocity b.ht.le (orderBound hk) (Nat.succ_pos k) hs hd
    (b.pos j) μ (b.pos j) Z (b.solves j) (b.rep j) ht x
  have hc : ContDiffAt ℝ 2 ((b.rep j).vel b.ht.le t) x :=
    ((eval_spatial (b.rep j).smoothV (projIcc 0 b.T b.ht.le t)).of_le (by simp)).contDiffAt
  rw [← hc.coordinate_laplacian_eq_laplacian] at hh
  exact hh

theorem LocalExtraction.acceleration_limit (hp : NonnegativeData Z) (x : Pt n) :
    TendstoUniformlyOn (fun j => b.acceleration (p.φ j) ∘ slabAt b.ht.le x)
      (p.acceleration ∘ slabAt b.ht.le x) atTop (Ioo 0 b.T) := by
  let K := ({x} : Set (Pt n)) ×ˢ (univ : Set (Icc (0:ℝ) b.T))
  have hk' : IsCompact K := isCompact_singleton.prod isCompact_univ
  have hh := ((p.diffusion_zero.conv K hk').sub (p.advective.conv K hk')).add
    (p.force_limit hp _ (isCompact_singleton (x:=x)))
  have he : ((fun _ : Slab n b.T => (0 : Pt n)) - slabAdv p.velocity) +
      slabForce σ p.rho p.velocity = p.acceleration :=
    funext fun z => by simp [LocalExtraction.acceleration]
  rw [he] at hh
  exact (hh.comp (slabAt b.ht.le x)).mono fun _ _ => ⟨mem_singleton x,mem_univ _⟩

theorem LocalExtraction.velocity_equation (hp : NonnegativeData Z) (x : Pt n)
    (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (fun s => p.velocity (slabAt b.ht.le x s))
      (p.acceleration (slabAt b.ht.le x t)) t :=
  hasDerivAt_of_tendstoUniformlyOn (f := fun j s => b.vel (p.φ j) (slabAt b.ht.le x s))
    isOpen_Ioo (p.acceleration_limit hp x)
    (Eventually.of_forall fun j _ h => b.velocity_equation (p.φ j) x h)
    (fun s _ => p.vel_point (projIcc 0 b.T b.ht.le s) x) ht

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.velocity_equation
#print axioms EAS.Mild.LocalExtraction.acceleration_limit
#print axioms EAS.Mild.LocalExtraction.velocity_equation

