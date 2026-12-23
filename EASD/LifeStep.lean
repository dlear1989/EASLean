import EASD.JoinClosed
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

omit [NeZero n] in
theorem ClassicalEuler.mass_norm_eq (c : ClassicalEuler σ Z T) (a : Icc (0:ℝ) T) :
    ‖massClass (c.W a).1‖ = ‖massClass Z.1‖ := by
  rw [← (density_L1_representative _ _ (c.density a)).2]
  rw [show (fun x => |c.rho a x|) = c.rho a from
    funext fun x => abs_of_nonneg (c.sign a a.property x)]
  exact c.mass a a.property

include hk hs hd in
theorem EulerPath.restart_eq (c : EulerPath σ Z T) (a z : Icc (0:ℝ) T)
    (b : ClassicalEuler σ (c.W a) S) (j : (z:ℝ)-a ∈ Icc (0:ℝ) S) :
    c.W z = b.W ⟨z-a,j⟩ ∧ c.rho z = b.rho (z-a) ∧ c.vel z = b.vel (z-a) := by
  have he := c.agree_from b.asPath hk hs hd a _ b.asPath.initial.symm (z-a) j.1
    (by simpa using z.property.2) (by simpa using j.2)
  have hw : c.W z = b.asPath.W ⟨z-a,j⟩ := by simpa using he
  exact ⟨hw,(c.same_at b.asPath _ _).mp hw⟩

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.mass_norm_eq
#print axioms EAS.Mild.EulerPath.restart_eq

