import EASD.JoinFields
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

structure Overlap (c : EulerPath σ Z T) (b : EulerPath σ Y S) (s : ℝ) : Prop where
  start : 0 ≤ s
  before : s < T
  after : T < s+S
  rho : ∀ r ∈ Icc s T, c.rho r = b.rho (r-s)
  vel : ∀ r ∈ Icc s T, c.vel r = b.vel (r-s)

theorem Overlap.rates (h : Overlap c b s) (r : ℝ) (j : r ∈ Icc s T) :
    rhoRate c.rho c.vel r = rhoRate b.rho b.vel (r-s) ∧
    velRate σ c.rho c.vel r = velRate σ b.rho b.vel (r-s) := by
  unfold rhoRate velRate
  rw [h.rho r j,h.vel r j]
  exact ⟨rfl,rfl⟩

theorem stitch_rhoRate (s : ℝ) (c : EulerPath σ Z T) (b : EulerPath σ Y S) :
    rhoRate (stitch s T c.rho b.rho) (stitch s T c.vel b.vel) =
      stitch s T (rhoRate c.rho c.vel) (rhoRate b.rho b.vel) :=
  stitch_map s T driftR c.rho b.rho c.vel b.vel

theorem Overlap.equations (h : Overlap c b s) :
    ClosedEuler σ (s+S) (stitch s T c.rho b.rho) (stitch s T c.vel b.vel) := by
  have hv : velRate σ (stitch s T c.rho b.rho) (stitch s T c.vel b.vel) =
      stitch s T (velRate σ c.rho c.vel) (velRate σ b.rho b.vel) :=
    stitch_map s T (fun r u x => -fderiv ℝ u x (u x) + physicalAlignment σ r u x)
      c.rho b.rho c.vel b.vel
  constructor
  · rw [stitch_rhoRate]
    exact stitch_equation h.before h.rho (fun r j => (h.rates r j).1)
      c.equations.density b.equations.density
  · rw [hv]
    exact stitch_equation h.before h.vel (fun r j => (h.rates r j).2)
      c.equations.velocity b.equations.velocity

end
end EAS.Mild
#print axioms EAS.Mild.Overlap.rates
#print axioms EAS.Mild.stitch_rhoRate
#print axioms EAS.Mild.Overlap.equations

