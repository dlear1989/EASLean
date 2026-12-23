import EASD.RestartUniform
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

variable [NeZero n] {σ : ℝ}

/-- Restart at an interior time, reaching strictly beyond the old right endpoint. -/
theorem restart_across (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (A : ℝ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {Z : StateSpace n (k+1)} {T : ℝ}
      (c : EulerPath σ Z T) (s : Icc (0:ℝ) T), NonnegativeData (c.W s) →
      initialSize (c.W s) ≤ A → T < (s:ℝ)+τ →
      ∃ S : ℝ, T < (s:ℝ)+S ∧ ∃ b : ClassicalEuler σ (c.W s) S,
        ∀ d : ℝ, ∀ j : d ∈ Icc (0:ℝ) S, ∀ e : (s:ℝ)+d ≤ T,
          c.W ⟨s+d,add_nonneg s.property.1 j.1,e⟩ = b.W ⟨d,j⟩ ∧
          c.rho (s+d) = b.rho d ∧ c.vel (s+d) = b.vel d := by
  obtain ⟨τ,hτ,h⟩ := local_classical_uniform hk hs hd A hA
  refine ⟨τ,hτ,?_⟩
  intro Z T c s hp ha hgap
  obtain ⟨S,hS,⟨b⟩⟩ := h (c.W s) hp ha
  refine ⟨S,hgap.trans_le (add_le_add_right hS _),b,?_⟩
  intro d j e
  have he := c.agree_from b.asPath hk hs hd s _ b.asPath.initial.symm d j.1 e
    (by simpa using j.2)
  have he' : c.W ⟨s+d,add_nonneg s.property.1 j.1,e⟩ = b.asPath.W ⟨d,j⟩ := by
    simpa using he
  exact ⟨he',(c.same_at b.asPath _ _).mp he'⟩

end
end EAS.Mild
#print axioms EAS.Mild.restart_across

