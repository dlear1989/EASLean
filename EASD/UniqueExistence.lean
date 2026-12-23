import EASD.UniqueCompare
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

variable [NeZero n] {σ : ℝ} {Z : StateSpace n (k+1)} (c : ClassicalEuler σ Z T)

variable {S : ℝ} (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
include hk hs hd

theorem ClassicalEuler.unique_on_overlap (b : EulerPath σ Z S)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (hz : t ∈ Icc (0:ℝ) S) :
    c.W ⟨t,ht⟩ = b.W ⟨t,hz⟩ ∧ c.rho t = b.rho t ∧ c.vel t = b.vel t := by
  have he : c.W ⟨t,ht⟩ = b.W ⟨t,hz⟩ := by
    have hh := c.asPath.agree_from b hk hs hd _ _ (c.asPath.initial.trans b.initial.symm)
      t ht.1 (by simpa using ht.2) (by simpa using hz.2)
    simpa [ClassicalEuler.asPath] using hh
  exact ⟨he,(c.asPath.same_at b _ _).mp he⟩

/-- Only the physical time interval matters. Extensions outside it need not coincide. -/
theorem local_classical_unique :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∃ c : ClassicalEuler σ Z (1/(2*C*initialSize Z)),
        ∀ S : ℝ, ∀ b : EulerPath σ Z S, ∀ t : ℝ,
        ∀ ht : t ∈ Icc (0:ℝ) (1/(2*C*initialSize Z)), ∀ hz : t ∈ Icc (0:ℝ) S,
          c.W ⟨t,ht⟩ = b.W ⟨t,hz⟩ ∧ c.rho t = b.rho t ∧ c.vel t = b.vel t := by
  obtain ⟨C,hC,h⟩ := local_classical_existence hk hs hd
  refine ⟨C,hC,fun Z hp => ?_⟩
  obtain ⟨a⟩ := h Z hp
  exact ⟨a,fun S b => a.unique_on_overlap hk hs hd b⟩

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.unique_on_overlap
#print axioms EAS.Mild.local_classical_unique

