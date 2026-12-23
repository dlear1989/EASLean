import EASD.LifeCoefficient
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

/-- Only the estimate on a prefix of one restarted solution is required. -/
def LocalHigh (hk : (n : ℝ) < 2 * k) (σ : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧ ∀ A : ℝ, 0 < A → ∃ τ : ℝ, 0 < τ ∧
    ∀ Y : StateSpace n (k+1), NonnegativeData Y → initialSize Y ≤ A →
      ∃ S : ℝ, τ ≤ S ∧ ∃ b : EulerPath σ Y S,
        ∀ z : Icc (0:ℝ) S, (∀ a : Icc (0:ℝ) S, a ≤ z → coefficientSize hk (b.W a) ≤ B) →
          highSize (b.W z) ≤ highSize Y * Real.exp (K*z.val)

include hk hs hd
theorem EulerPath.restart_prefix (c : EulerPath σ Z T) (a : Icc (0:ℝ) T)
    (b : EulerPath σ (c.W a) S) (z : Icc (0:ℝ) S) (he : (a:ℝ)+z ≤ T)
    {B : ℝ} (hb : ∀ i, coefficientSize hk (c.W i) ≤ B) :
    ∀ i : Icc (0:ℝ) S, i ≤ z → coefficientSize hk (b.W i) ≤ B := by
  intro i hi
  have hj : (a:ℝ)+i ≤ T := (add_le_add_right (show (i:ℝ) ≤ z from hi) a.val).trans he
  have hw := c.agree_from b hk hs hd a _ b.initial.symm i i.property.1 hj
    (by simpa using i.property.2)
  have he' : c.W ⟨(a:ℝ)+i,add_nonneg a.property.1 i.property.1,hj⟩ = b.W i := by
    simpa using hw
  rw [← he']
  exact hb _

theorem global_high_of_local (hl : LocalHigh hk σ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : StateSpace n (k+1)}, NonnegativeData Z →
      ∀ {T : ℝ} (c : EulerPath σ Z T), (∀ i, coefficientSize hk (c.W i) ≤ B) →
      ∀ t : Icc (0:ℝ) T, highSize (c.W t) ≤ highSize Z * Real.exp (K*t.val) := by
  obtain ⟨K,hK,h⟩ := hl B hB
  refine ⟨K,hK,?_⟩
  intro Z hp T c hb t
  obtain ⟨A,hA,hb'⟩ := c.size_bound
  obtain ⟨τ,hτ,hh⟩ := h A hA
  let P := fun r => highSize (c.atTime r) ≤ highSize Z * Real.exp (K*r)
  have hi : P 0 := by
    unfold P
    rw [c.atTime_eq (left_mem_Icc.mpr c.positive.le),c.initial]
    simp
  have step (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hr : r ≤ T)
      (hm : τ⁻¹*(r-a) ≤ 1/2) (ih : P a) : P r := by
    let i : Icc (0:ℝ) T := ⟨a,ha,har.le.trans hr⟩
    obtain ⟨S,hS,b,hc⟩ := hh _ (c.propagate hk hs hd hp i).1 (hb' i)
    rw [inv_mul_le_iff₀ hτ] at hm
    let z : Icc (0:ℝ) S := ⟨r-a,sub_nonneg.mpr har.le,by linarith⟩
    have he : (i:ℝ)+z ≤ T := by change a+(r-a) ≤ T; linarith
    have hg := hc z (c.restart_prefix hk hs hd i b z he hb)
    have hw := c.agree_from b hk hs hd i _ b.initial.symm z z.property.1 he
      (by simpa using z.property.2)
    have j : r ∈ Icc (0:ℝ) T := ⟨ha.trans har.le,hr⟩
    have hw' : c.W ⟨r,j⟩ = b.W z := by simpa [i,z] using hw
    unfold P at ih ⊢
    rw [c.atTime_eq i.property] at ih
    rw [c.atTime_eq j,hw']
    apply hg.trans
    refine (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc,← Real.exp_add,show K*a + K*(z:ℝ) = K*r by dsimp [z]; ring]
  have he := short_to_global _ T step hi t t.property
  unfold P at he
  rw [c.atTime_eq t.property] at he
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.restart_prefix
#print axioms EAS.Mild.global_high_of_local

