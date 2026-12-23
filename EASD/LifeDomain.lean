import EASD.LifePositive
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

def lifetimes (σ : ℝ) (Z : StateSpace n (k+1)) : Set ℝ :=
  {T | Nonempty (EulerPath σ Z T)}

include hk hs hd
theorem lifetimes_nonempty (hp : NonnegativeData Z) : (lifetimes σ Z).Nonempty := by
  obtain ⟨_,_,h⟩ := local_classical_existence hk hs hd
  obtain ⟨b⟩ := h Z hp
  exact ⟨_,⟨b.asPath⟩⟩

theorem lifetime_later (hp : NonnegativeData Z) (c : EulerPath σ Z T) :
    ∃ U ∈ lifetimes σ Z, T < U := by
  obtain ⟨U,hU,d,_⟩ := c.extend_closed hk hs hd (c.positive_data hk hs hd hp)
  exact ⟨U,⟨d⟩,hU⟩

theorem lifetime_dichotomy (hp : NonnegativeData Z) :
    (∀ t : ℝ, ∃ U ∈ lifetimes σ Z, t < U) ∨
    ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧
      (∀ U ∈ lifetimes σ Z, U < L) ∧ (∀ t < L, ∃ U ∈ lifetimes σ Z, t < U) := by
  by_cases hb : BddAbove (lifetimes σ Z)
  · right
    have hn := lifetimes_nonempty hk hs hd hp
    have he := isLUB_csSup hn hb
    obtain ⟨t,ht⟩ := hn
    obtain ⟨c⟩ := ht
    refine ⟨_,c.positive.trans_le (he.1 (show t ∈ lifetimes σ Z from ⟨c⟩)),he,?_,?_⟩
    · rintro U ⟨d⟩
      obtain ⟨V,hV,h⟩ := lifetime_later hk hs hd hp d
      exact h.trans_le (he.1 hV)
    · intro a ha
      by_contra! h
      exact (not_le.mpr ha) (he.2 h)
  · exact Or.inl (not_bddAbove_iff.mp hb)

end
end EAS.Mild
#print axioms EAS.Mild.lifetimes_nonempty
#print axioms EAS.Mild.lifetime_later
#print axioms EAS.Mild.lifetime_dichotomy

