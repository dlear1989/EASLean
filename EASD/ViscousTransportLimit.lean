import EASD.ViscousJointJets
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

def slabAdv (v : Slab n T → Pt n) (z : Slab n T) :=
  fderiv ℝ (fun x => v (x,z.2)) z.1 (v z)

def slabLap (v : Slab n T → Pt n) (z : Slab n T) :=
  PDE.laplacian (fun x => v (x,z.2)) z.1

theorem LocalExtraction.advective :
    JointLimit (fun j => slabAdv (b.vel (p.φ j))) (slabAdv p.velocity) := by
  have hc (i : Fin n) : JointLimit (fun j z => b.vel (p.φ j) z i)
      (fun z => p.velocity z i) :=
    (p.joint_v [] (by simp)).map (EuclideanSpace.proj i) (EuclideanSpace.proj i).continuous
  have hh (i : Fin n) := (hc i).combine (p.joint_v [i] (by simp)) (· • ·)
    (by exact continuous_fst.smul continuous_snd)
  have he (v : Slab n b.T → Pt n) : slabAdv v =
      (fun z => ∑ i : Fin n, v z i • vectorPartial [i] v z) :=
    funext fun z => fderiv_apply_eq_sum_smul_partialDeriv (fun x => v (x,z.2)) z.1 (v z)
  simp_rw [he]
  exact joint_sum hh

theorem LocalExtraction.diffusion_zero :
    JointLimit (fun j z => b.e (p.φ j) • slabLap (b.vel (p.φ j)) z)
      (fun _ => (0 : Pt n)) := by
  have hh : JointLimit (fun j => slabLap (b.vel (p.φ j))) (slabLap p.velocity) :=
    joint_sum (fun i => p.joint_v [i,i] (by simp))
  have he : JointLimit (fun j (_ : Slab n b.T) => b.e (p.φ j)) (fun _ => (0:ℝ)) :=
    joint_const p.viscosity
  simpa only [zero_smul] using he.combine hh (· • ·) (by exact continuous_fst.smul continuous_snd)

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.advective
#print axioms EAS.Mild.LocalExtraction.diffusion_zero

