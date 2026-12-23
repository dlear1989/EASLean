import EASD.LifeDomain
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
theorem lifespan_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : StateSpace n (k+1)}, NonnegativeData Z →
      ∀ {L : ℝ}, L ∈ upperBounds (lifetimes σ Z) →
      ∀ {T : ℝ} (c : EulerPath σ Z T) (a : Icc (0:ℝ) T), (a:ℝ) < T →
      (a:ℝ)+1/(2*C*initialSize (c.W a)) ≤ L := by
  obtain ⟨C,hC,h⟩ := local_classical_existence hk hs hd
  refine ⟨C,hC,?_⟩
  intro Z hp L hL T c a ha
  by_cases he : T < (a:ℝ)+1/(2*C*initialSize (c.W a))
  · obtain ⟨b⟩ := h _ (c.propagate hk hs hd hp a).1
    have ho := overlap_of_restart (c:=c) hk hs hd a ha b.asPath he
    exact hL (show _ ∈ lifetimes σ Z from ⟨ho.glue⟩)
  · exact (le_of_not_gt he).trans (hL (show T ∈ lifetimes σ Z from ⟨c⟩))

theorem lifespan_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ {Z : StateSpace n (k+1)}, NonnegativeData Z →
      ∀ {L : ℝ}, L ∈ upperBounds (lifetimes σ Z) →
      ∀ {T : ℝ} (c : EulerPath σ Z T) (a : Icc (0:ℝ) T), (a:ℝ) < T →
      B ≤ (L-(a:ℝ))*initialSize (c.W a) := by
  obtain ⟨C,hC,h⟩ := lifespan_lower hk hs hd
  refine ⟨1/(2*C),by positivity,?_⟩
  intro Z hp L hL T c a ha
  have hm := lt_of_lt_of_le zero_lt_one (initial_one (c.W a))
  rw [← div_le_iff₀ hm]
  rw [show 1 / (2*C) / initialSize (c.W a) = 1/(2*C*initialSize (c.W a)) by ring]
  have he := h hp hL c a ha
  exact le_sub_iff_add_le'.mpr he

end
end EAS.Mild
#print axioms EAS.Mild.lifespan_lower
#print axioms EAS.Mild.lifespan_rate

