import EASD.UniqueExistence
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

omit [NeZero n] in
theorem ClassicalEuler.restart_data (s : Icc (0:ℝ) T) : NonnegativeData (c.W s) := by
  unfold NonnegativeData
  filter_upwards [c.density s] with x hx
  rw [hx]
  exact c.sign s s.property x

theorem restart_uniform (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (A : ℝ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {Z : StateSpace n (k+1)} {T : ℝ}
      (c : ClassicalEuler σ Z T) (s : Icc (0:ℝ) T), initialSize (c.W s) ≤ A →
      ∃ S : ℝ, τ ≤ S ∧ ∃ b : ClassicalEuler σ (c.W s) S,
        ∀ d : ℝ, ∀ j : d ∈ Icc (0:ℝ) S, ∀ e : (s:ℝ)+d ≤ T,
          c.W ⟨s+d,add_nonneg s.property.1 j.1,e⟩ = b.W ⟨d,j⟩ := by
  obtain ⟨τ,hτ,h⟩ := local_classical_uniform hk hs hd A hA
  refine ⟨τ,hτ,?_⟩
  intro Z T c s ha
  obtain ⟨S,hS,⟨b⟩⟩ := h (c.W s) (c.restart_data s) ha
  refine ⟨S,hS,b,?_⟩
  intro d j e
  have he := c.asPath.agree_from b.asPath hk hs hd s _ b.asPath.initial.symm d j.1 e
    (by simpa using j.2)
  simpa [ClassicalEuler.asPath] using he

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.restart_data
#print axioms EAS.Mild.restart_uniform

