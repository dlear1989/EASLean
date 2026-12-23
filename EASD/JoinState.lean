import EASD.JoinEuler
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

def EulerPath.atTime (c : EulerPath σ Z T) (r : ℝ) :=
  c.W (projIcc 0 T c.positive.le r)

theorem EulerPath.atTime_eq (c : EulerPath σ Z T) {r : ℝ} (j : r ∈ Icc (0:ℝ) T) :
    c.atTime r = c.W ⟨r,j⟩ := by
  unfold EulerPath.atTime
  rw [projIcc_of_mem c.positive.le j]

theorem EulerPath.atTime_cont (c : EulerPath σ Z T) : Continuous c.atTime :=
  c.W.continuous.comp continuous_projIcc

theorem Overlap.state (h : Overlap c b s) {r : ℝ} (j : r ∈ Icc s T) :
    c.atTime r = b.atTime (r-s) := by
  have hj : r-s ∈ Icc (0:ℝ) S :=
    ⟨sub_nonneg.mpr j.1,sub_le_iff_le_add'.mpr (j.2.trans h.after.le)⟩
  rw [c.atTime_eq ⟨h.start.trans j.1,j.2⟩,b.atTime_eq hj]
  exact (c.same_at b _ _).mpr ⟨h.rho r j,h.vel r j⟩

def Overlap.path (h : Overlap c b s) : Path (StateSpace n (k+1)) (s+S) :=
  ⟨fun z => if (z:ℝ) ≤ T then c.atTime z else b.atTime (z-s),by
    refine continuous_if_le continuous_subtype_val continuous_const
      (c.atTime_cont.comp continuous_subtype_val).continuousOn
      (b.atTime_cont.comp (continuous_subtype_val.sub continuous_const)).continuousOn ?_
    intro z hz
    exact h.state ⟨h.before.le.trans hz.ge,hz.le⟩⟩

theorem Overlap.path_left (h : Overlap c b s) (z : Icc (0:ℝ) (s+S)) (j : (z:ℝ) ≤ T) :
    h.path z = c.W ⟨z,z.property.1,j⟩ := by
  change (if (z:ℝ) ≤ T then c.atTime z else b.atTime (z-s)) = _
  rw [ite_eq_left j,c.atTime_eq ⟨z.property.1,j⟩]

theorem Overlap.path_right (h : Overlap c b s) (z : Icc (0:ℝ) (s+S)) (j : T < (z:ℝ)) :
    h.path z = b.W ⟨z-s,sub_nonneg.mpr (h.before.trans j).le,
      sub_le_iff_le_add'.mpr z.property.2⟩ := by
  change (if (z:ℝ) ≤ T then c.atTime z else b.atTime (z-s)) = _
  rw [ite_eq_right (not_le.mpr j),b.atTime_eq
    ⟨sub_nonneg.mpr (h.before.trans j).le,sub_le_iff_le_add'.mpr z.property.2⟩]

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.atTime_eq
#print axioms EAS.Mild.EulerPath.atTime_cont
#print axioms EAS.Mild.Overlap.state
#print axioms EAS.Mild.Overlap.path_left
#print axioms EAS.Mild.Overlap.path_right

