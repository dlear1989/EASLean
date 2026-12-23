import EASD.ViscousJointCalculus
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

def vectorPartial (a : List (Fin n)) (v : Slab n T → Pt n) (z : Slab n T) :=
  iteratedPartialDeriv a (fun x => v (x,z.2)) z.1

theorem LocalExtraction.regular_velocity (s : Icc (0:ℝ) b.T) :
    ContDiff ℝ 2 (fun x => p.velocity (x,s)) :=
  contDiff_euclidean.mpr fun i => (p.velocity_limit i).regular s

theorem LocalExtraction.joint_rho (a : List (Fin n)) (ha : a.length ≤ 1) :
    JointLimit (fun j => slabPartial a (b.rho (p.φ j))) (slabPartial a p.rho) :=
  slab_joint (p.density_limit.joint a ha) (p.density_limit.conv a ha)

theorem LocalExtraction.joint_v (a : List (Fin n)) (ha : a.length ≤ 2) :
    JointLimit (fun j => vectorPartial a (b.vel (p.φ j))) (vectorPartial a p.velocity) := by
  have hh (i : Fin n) : JointLimit
      (fun j z => vectorPartial a (b.vel (p.φ j)) z i) (fun z => vectorPartial a p.velocity z i) := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
    have he : (fun z => vectorPartial a p.velocity z i) = slabPartial a (p.vel i) := by
      funext z
      exact (congrFun (map_finite_partials (m:=2) L (p.regular_velocity z.2) a ha) z.1).symm
    have hf : (fun j z => vectorPartial a (b.vel (p.φ j)) z i) =
        (fun j => slabPartial a (fun z => b.vel (p.φ j) z i)) := by
      funext j z
      exact (congrFun (map_partials L (eval_spatial (b.rep (p.φ j)).smoothV z.2) a) z.1).symm
    rw [he,hf]
    exact slab_joint ((p.velocity_limit i).joint a ha) ((p.velocity_limit i).conv a ha)
  exact ⟨(PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_pi fun i => (hh i).cont),fun K hK => vector_uniform _ _ fun i => (hh i).conv K hK⟩

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.regular_velocity
#print axioms EAS.Mild.LocalExtraction.joint_rho
#print axioms EAS.Mild.LocalExtraction.joint_v

