import EASD.LifeRate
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

def traceSet (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) : Set (StateSpace n (k+1)) :=
  {X | ∃ T : ℝ, ∃ c : EulerPath σ Z T, ∃ j : t ∈ Icc (0:ℝ) T, c.W ⟨t,j⟩ = X}

def lifeState (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) : StateSpace n (k+1) := by
  classical
  exact if h : (traceSet σ Z t).Nonempty then h.choose else Z

include hk hs hd
theorem EulerPath.same_time (c : EulerPath σ Z T) (b : EulerPath σ Z S)
    (j : t ∈ Icc (0:ℝ) T) (i : t ∈ Icc (0:ℝ) S) :
    c.W ⟨t,j⟩ = b.W ⟨t,i⟩ := by
  have he := c.agree_from b hk hs hd _ _ (c.initial.trans b.initial.symm)
    t j.1 (by simpa using j.2) (by simpa using i.2)
  simpa using he

theorem lifeState_eq (c : EulerPath σ Z T) (j : t ∈ Icc (0:ℝ) T) :
    lifeState σ Z t = c.W ⟨t,j⟩ := by
  have he : (traceSet σ Z t).Nonempty := ⟨_,T,c,j,rfl⟩
  unfold lifeState
  rw [dite_eq_left he]
  obtain ⟨S,b,i,hb⟩ := he.choose_spec
  exact hb.symm.trans (EulerPath.same_time hk hs hd b c i j)

theorem lifeState_cont (c : EulerPath σ Z T) :
    ContinuousOn (lifeState σ Z) (Icc (0:ℝ) T) := by
  apply c.atTime_cont.continuousOn.congr
  intro r j
  exact (lifeState_eq hk hs hd c j).trans (c.atTime_eq j).symm

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.same_time
#print axioms EAS.Mild.lifeState_eq
#print axioms EAS.Mild.lifeState_cont

