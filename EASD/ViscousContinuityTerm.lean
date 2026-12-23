import EASD.ViscousTestLimit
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

def transportR (f : Slab n T → ℝ) (v : Slab n T → Pt n) (z : Slab n T) :=
  -(∑ i : Fin n, v z i * slabPartial [i] f z) -
    f z * (∑ i : Fin n, slabPartial [i] (fun w => v w i) z)

def diffusionR (f : Slab n T → ℝ) (z : Slab n T) :=
  PDE.laplacian (fun y => f (y,z.2)) z.1

theorem LocalExtraction.transport_limit :
    JointLimit (fun j => transportR (b.rho (p.φ j)) (b.vel (p.φ j))) (transportR p.rho p.velocity) := by
  have hv (i : Fin n) (a : List (Fin n)) (ha : a.length ≤ 2) :
      JointLimit (fun j => slabPartial a (fun z => b.vel (p.φ j) z i))
        (slabPartial a (fun z => p.velocity z i)) :=
    slab_joint ((p.velocity_limit i).joint a ha) ((p.velocity_limit i).conv a ha)
  have ha := joint_sum (fun i => (hv i [] (by simp)).combine (p.joint_rho [i] (by simp))
    (· * ·) (by exact continuous_fst.mul continuous_snd))
  have hd := joint_sum (fun i => hv i [i] (by simp))
  have hc := (p.joint_rho [] (by simp)).combine hd (· * ·) (by exact continuous_fst.mul continuous_snd)
  exact (ha.map Neg.neg continuous_neg).combine hc (· - ·) (by exact continuous_fst.sub continuous_snd)

theorem TimedFamily.transport_cont (j : ℕ) :
    Continuous (transportR (b.rho j) (b.vel j)) := by
  have hr (a) : Continuous (slabPartial a (b.rho j)) := ((b.rep j).joint a).1
  have hv (i : Fin n) : Continuous (slabPartial [i] (fun z => b.vel j z i)) := by
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
    have he : slabPartial [i] (fun z => b.vel j z i) = L ∘ vectorPartial [i] (b.vel j) :=
      funext fun z => congrFun (map_partials L (eval_spatial (b.rep j).smoothV z.2) [i]) z.1
    rw [he]
    exact L.continuous.comp ((b.rep j).joint [i]).2
  have hc (i : Fin n) : Continuous (fun z => b.vel j z i) :=
    (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).continuous.comp ((b.rep j).joint []).2
  exact (continuous_finsetSum _ (fun i _ => (hc i).mul (hr [i]))).neg.sub
    ((hr []).mul (continuous_finsetSum _ (fun i _ => hv i)))

theorem TimedFamily.diffusion_cont (j : ℕ) :
    Continuous (diffusionR (b.rho j)) :=
  continuous_finsetSum Finset.univ (fun i _ => ((b.rep j).joint [i,i]).1)

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.transport_limit
#print axioms EAS.Mild.TimedFamily.transport_cont
#print axioms EAS.Mild.TimedFamily.diffusion_cont

