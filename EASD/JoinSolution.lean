import EASD.JoinState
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

def Overlap.glue (h : Overlap c b s) : EulerPath σ Z (s+S) where
  positive := c.positive.trans h.after
  W := h.path
  rho := stitch s T c.rho b.rho
  vel := stitch s T c.vel b.vel
  initial := (h.path_left _ c.positive.le).trans c.initial
  density := by
    intro z
    unfold stitch joinTime
    split
    · rename_i j
      rw [h.path_left z j]
      exact c.density _
    · rename_i j
      rw [h.path_right z (lt_of_not_ge j)]
      exact b.density _
  velocity := by
    intro z
    unfold stitch joinTime
    split
    · rename_i j
      rw [h.path_left z j]
      exact c.velocity _
    · rename_i j
      rw [h.path_right z (lt_of_not_ge j)]
      exact b.velocity _
  spaceR := by
    intro z
    unfold stitch joinTime
    split
    · exact c.spaceR _
    · exact b.spaceR _
  spaceV := by
    intro z
    unfold stitch joinTime
    split
    · exact c.spaceV _
    · exact b.spaceV _
  rc := stitch_cont h.before h.rho c.rc b.rc
  uc := stitch_cont h.before h.vel c.uc b.uc
  rateR := by
    rw [stitch_rhoRate]
    exact stitch_cont h.before (fun r j => (h.rates r j).1) c.rateR b.rateR
  equations := h.equations

theorem Overlap.old (h : Overlap c b s) (r : ℝ) (j : r ∈ Icc (0:ℝ) T) :
    h.glue.W ⟨r,j.1,j.2.trans h.after.le⟩ = c.W ⟨r,j⟩ ∧
      h.glue.rho r = c.rho r ∧ h.glue.vel r = c.vel r := by
  have hw : h.glue.W ⟨r,j.1,j.2.trans h.after.le⟩ = c.W ⟨r,j⟩ :=
    h.path_left _ j.2
  exact ⟨hw,(h.glue.same_at c _ _).mp hw⟩

theorem Overlap.new (h : Overlap c b s) (r : ℝ) (j : r ∈ Icc (0:ℝ) S) :
    h.glue.W ⟨s+r,add_nonneg h.start j.1,add_le_add_right j.2 s⟩ = b.W ⟨r,j⟩ ∧
      h.glue.rho (s+r) = b.rho r ∧ h.glue.vel (s+r) = b.vel r := by
  have he : h.glue.rho (s+r) = b.rho r ∧ h.glue.vel (s+r) = b.vel r := by
    change stitch s T c.rho b.rho (s+r) = _ ∧ stitch s T c.vel b.vel (s+r) = _
    unfold stitch joinTime
    split
    · rename_i hr
      have hj : s+r ∈ Icc s T := ⟨le_add_of_nonneg_right j.1,hr⟩
      simpa using And.intro (h.rho _ hj) (h.vel _ hj)
    · simp
  exact ⟨(h.glue.same_at b _ _).mpr he,he⟩

end
end EAS.Mild
#print axioms EAS.Mild.Overlap.glue
#print axioms EAS.Mild.Overlap.old
#print axioms EAS.Mild.Overlap.new

