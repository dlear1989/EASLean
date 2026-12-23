import EASD.JoinSolution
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

variable {S s σ : ℝ} {Z Y : StateSpace n (k+1)}
    {c : EulerPath σ Z T} {b : EulerPath σ Y S}

def EulerPath.Nonnegative (c : EulerPath σ Z T) :=
  ∀ r ∈ Icc (0:ℝ) T, ∀ x, 0 ≤ c.rho r x

theorem EulerPath.Nonnegative.data (hc : c.Nonnegative) (a : Icc (0:ℝ) T) :
    NonnegativeData (c.W a) := by
  unfold NonnegativeData
  filter_upwards [c.density a] with x hx
  rw [hx]
  exact hc a a.property x

theorem Overlap.nonnegative (h : Overlap c b s) (hc : c.Nonnegative) (hb : b.Nonnegative) :
    h.glue.Nonnegative := by
  intro r j x
  by_cases ht : r ≤ T
  · rw [(h.old r ⟨j.1,ht⟩).2.1]
    exact hc r ⟨j.1,ht⟩ x
  · have hj : r-s ∈ Icc (0:ℝ) S :=
      ⟨sub_nonneg.mpr (h.before.trans (lt_of_not_ge ht)).le,sub_le_iff_le_add'.mpr j.2⟩
    have he := (h.new _ hj).2.1
    rw [add_sub_cancel] at he
    rw [he]
    exact hb _ hj x

theorem overlap_of_restart [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n)
    (a : Icc (0:ℝ) T) (ha : (a:ℝ) < T)
    (b : EulerPath σ (c.W a) S) (he : T < (a:ℝ)+S) : Overlap c b a := by
  have hh (r : ℝ) (j : r ∈ Icc (a:ℝ) T) :
      c.rho r = b.rho (r-a) ∧ c.vel r = b.vel (r-a) := by
    have hj : r-a ∈ Icc (0:ℝ) S :=
      ⟨sub_nonneg.mpr j.1,sub_le_iff_le_add'.mpr (j.2.trans he.le)⟩
    have hw := c.agree_from b hk hs hd a _ b.initial.symm (r-a) hj.1
      (by simpa using j.2) (by simpa using hj.2)
    simpa using (c.same_at b _ _).mp hw
  exact ⟨a.property.1,ha,he,fun r j => (hh r j).1,fun r j => (hh r j).2⟩

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.Nonnegative.data
#print axioms EAS.Mild.Overlap.nonnegative
#print axioms EAS.Mild.overlap_of_restart

