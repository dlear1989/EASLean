import EASD.InteriorJoint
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open scoped BoundedContinuousFunction
variable (c : InteriorPath σ Z T)

include hk hs hd
theorem InteriorPath.force_joint :
    Continuous (fun p : ℝ × Pt n => physicalAlignment σ (c.R p.1) (c.V p.1) p.2) := by
  let F := fun s => physicalAlignment σ (c.R s) (c.V s)
  let A := forceCLM (Nat.succ_pos k) (orderBound hk) hs hd
  let W := fun s => baseMap (A (c.W s).1 (c.W s).2)
  have hc : Continuous W := baseMap.continuous.comp
    ((A.continuous.comp c.W.continuous.fst).clm_apply c.W.continuous.snd)
  have he (s : Icc (0:ℝ) T) : ⇑(W s) =ᵐ[volume] F s :=
    (forceCLM_ae (Nat.succ_pos k) (orderBound hk) hs hd (c.W s).1 (c.W s).2).trans
      (physicalAlignment_congr (c.reps s).1 (c.reps s).2)
  have hp (s) : F (pin c.positive.le s) = F s := by
    unfold F
    rw [(c.pin_fields s).1,(c.pin_fields s).2]
  refine pinned_joint c.positive.le hp (bounded_of_lp ?_ hc he)
  intro s
  let a := projIcc 0 T c.positive.le s
  rw [← hp s]
  exact alignment_continuous (orderBound hk) hs hd (c.W a)
    (c.reg a).1.continuous (c.reps a).1 (c.reg a).2.continuous (c.reps a).2

end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.force_joint

