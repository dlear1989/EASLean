import EASD.JoinContinue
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

theorem EulerPath.size_bound (c : EulerPath σ Z T) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : Icc (0:ℝ) T, initialSize (c.W a) ≤ A := by
  obtain ⟨hu,hr,hm,hg⟩ := curve_components c.positive.le c.W
  have hc : ContinuousOn (fun t => initialSize (curve c.positive.le c.W t)) (Icc 0 T) :=
    articleSize_continuous hu.continuousOn hr.continuousOn hm.continuousOn hg.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun a => ?_⟩
  have he := hB a a.property
  rw [curve_apply] at he
  exact (le_abs_self _).trans (he.trans (le_max_right _ _))

variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
include hk hs hd

theorem extend_bounded (A : ℝ) (hA : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Z : StateSpace n (k+1)} {T : ℝ} (c : EulerPath σ Z T),
      c.Nonnegative → (∀ a : Icc (0:ℝ) T, initialSize (c.W a) ≤ A) →
      ∃ U : ℝ, T+δ ≤ U ∧ ∃ d : EulerPath σ Z U, c.Extends d ∧ d.Nonnegative := by
  obtain ⟨τ,hτ,h⟩ := extend_uniform hk hs hd A hA
  refine ⟨τ/2,by positivity,?_⟩
  intro Z T c hc hb
  have hT := c.positive
  let a : Icc (0:ℝ) T := ⟨max 0 (T-τ/2),le_max_left _ _,max_le hT.le (by linarith)⟩
  have ha : (a:ℝ) < T := max_lt hT (by linarith)
  have he : T-τ/2 ≤ (a:ℝ) := le_max_right _ _
  obtain ⟨U,hU,d,hc',hd'⟩ := h c hc a ha (hb a) (by linarith)
  exact ⟨U,by linarith,d,hc',hd'⟩

theorem EulerPath.extend_closed (c : EulerPath σ Z T) (hc : c.Nonnegative) :
    ∃ U : ℝ, T < U ∧ ∃ d : EulerPath σ Z U, c.Extends d ∧ d.Nonnegative := by
  obtain ⟨A,hA,hb⟩ := c.size_bound
  obtain ⟨δ,hδ,h⟩ := extend_bounded hk hs hd A hA
  obtain ⟨U,hU,d,he,hp⟩ := h c hc hb
  exact ⟨U,by linarith,d,he,hp⟩

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.size_bound
#print axioms EAS.Mild.extend_bounded
#print axioms EAS.Mild.EulerPath.extend_closed

