import EASD.HighCriterion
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

include hk hs hd
/-- Local well-posedness on the uniform interval and the maximal-time alternative. -/
theorem local_unique_continuation :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∃ c : ClassicalEuler σ Z (1/(2*C*initialSize Z)),
        (∀ S : ℝ, ∀ b : EulerPath σ Z S, ∀ t : ℝ,
        ∀ ht : t ∈ Icc (0:ℝ) (1/(2*C*initialSize Z)), ∀ hz : t ∈ Icc (0:ℝ) S,
          c.W ⟨t,ht⟩ = b.W ⟨t,hz⟩ ∧ c.rho t = b.rho t ∧ c.vel t = b.vel t) ∧
        ((∀ t : ℝ, ∃ U ∈ lifetimes σ Z, t < U) ∨
          ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧
            (∀ U ∈ lifetimes σ Z, U < L) ∧ (∀ t < L, ∃ U ∈ lifetimes σ Z, t < U) ∧
            (∫⁻ t in Ico (0:ℝ) L, ENNReal.ofReal (lifeG σ Z t)) = ⊤) := by
  obtain ⟨C,hC,h⟩ := local_classical_unique hk hs hd
  refine ⟨C,hC,fun Y hp => ?_⟩
  obtain ⟨c,hc⟩ := h Y hp
  refine ⟨c,hc,?_⟩
  rcases lifetime_dichotomy hk hs hd hp with h' | ⟨R,hr,he,ha,hb⟩
  · exact Or.inl h'
  · exact Or.inr ⟨R,hr,he,ha,hb,continuation_integral hk hs hd hp he⟩

end
end EAS.Mild
#print axioms EAS.Mild.local_unique_continuation

