import EASD.ViscousBoundedEuler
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

theorem TimedFamily.force_cont (j : ℕ) :
    Continuous (slabForce σ (b.rho j) (b.vel j)) := by
  let a := stateProduct (stateAlign (Nat.succ_pos k) (orderBound hk) hs hd) (b.U j) (b.U j)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (shiftPath a) :=
    alignment_orbit (orderBound hk) (Nat.succ_pos k) hs hd (b.smooth j)
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hc)
  have he (s : Icc (0:ℝ) b.T) : physicalAlignment σ (fun y => (b.rep j).R y s)
      (fun y => (b.rep j).V y s) = fun x => q.V x s := by
    have hh := (forceCLM_ae (Nat.succ_pos k) (orderBound hk) hs hd
      (b.U j s).1 (b.U j s).2).trans (physicalAlignment_congr ((b.rep j).repR s) ((b.rep j).repV s))
    exact Measure.eq_of_ae_eq (hh.symm.trans (q.repV s))
      (alignment_continuous (orderBound hk) hs hd (b.U j s)
        (eval_spatial (b.rep j).smoothR s).continuous ((b.rep j).repR s)
        (eval_spatial (b.rep j).smoothV s).continuous ((b.rep j).repV s))
      (eval_spatial q.smoothV s).continuous
  have ha : slabForce σ (b.rho j) (b.vel j) = fun z => q.V z.1 z.2 :=
    funext fun z => congrFun (he z.2) z.1
  rw [ha]
  exact (q.joint []).2

theorem LocalExtraction.force_cont (hp : NonnegativeData Z) :
    Continuous (slabForce σ p.rho p.velocity) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc := (p.force_limit hp _ (isCompact_closedBall z.1 1)).continuousOn
    (Eventually.frequently (Eventually.of_forall fun j => (b.force_cont (p.φ j)).continuousOn))
  exact hc.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one) univ_mem)

theorem LocalExtraction.acceleration_cont (hp : NonnegativeData Z) :
    Continuous p.acceleration :=
  p.advective.cont.neg.add (p.force_cont hp)

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.force_cont
#print axioms EAS.Mild.LocalExtraction.force_cont
#print axioms EAS.Mild.LocalExtraction.acceleration_cont

