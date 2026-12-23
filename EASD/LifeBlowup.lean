import EASD.LifeTrace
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
theorem below_lifetime (hL : IsLUB (lifetimes σ Z) L) (ht : t < L) :
    ∃ T : ℝ, t < T ∧ Nonempty (EulerPath σ Z T) := by
  by_contra! h
  apply (not_le.mpr ht)
  apply hL.2
  intro T hT
  exact le_of_not_gt fun he => (h T he).false (Classical.choice hT)

omit [NeZero n] in
theorem rate_to_top {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B) (hl : 0 < L)
    (h : ∀ t ∈ Ico (0:ℝ) L, B ≤ (L-t)*f t) :
    Tendsto f (𝓝[<] L) atTop := by
  apply tendsto_atTop.2
  intro A
  have ha : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
  have he : L-B/max A 1 < L := sub_lt_self _ (div_pos hB ha)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with t ht hj hz
  change t < L at ht
  have hb : (L-t)*max A 1 < B := (lt_div_iff₀ ha).mp (by linarith)
  exact (le_max_left A 1).trans (le_of_mul_le_mul_left
    (hb.le.trans (h t ⟨le_of_lt hz,ht⟩)) (sub_pos.mpr ht))

include hk hs hd
theorem finite_lifetime_rate (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ico (0:ℝ) L, B ≤ (L-t)*initialSize (lifeState σ Z t) := by
  obtain ⟨B,hB,h⟩ := lifespan_rate hk hs hd
  refine ⟨B,hB,fun t ht => ?_⟩
  obtain ⟨U,hu,⟨c⟩⟩ := below_lifetime hL ht.2
  rw [lifeState_eq hk hs hd c ⟨ht.1,hu.le⟩]
  exact h hp hL.1 c _ hu

theorem finite_lifetime_blowup (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    Tendsto (fun t => initialSize (lifeState σ Z t)) (𝓝[<] L) atTop := by
  obtain ⟨B,hB,h⟩ := finite_lifetime_rate hk hs hd hp hL
  obtain ⟨U,hu⟩ := lifetimes_nonempty hk hs hd hp
  have hU := hL.1 hu
  obtain ⟨c⟩ := hu
  exact rate_to_top hB (c.positive.trans_le hU) h

end
end EAS.Mild
#print axioms EAS.Mild.below_lifetime
#print axioms EAS.Mild.rate_to_top
#print axioms EAS.Mild.finite_lifetime_rate
#print axioms EAS.Mild.finite_lifetime_blowup

