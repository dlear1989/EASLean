import EASD.ArticleCompression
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
/-- At every finite maximal endpoint, however short the remaining time window,
the essential supremum of the velocity gradient exceeds any prescribed bound. -/
theorem maximal_gradient_unbounded (hp : NonnegativeData Z)
    (hL : IsLUB (lifetimes σ Z) L) {a : ℝ} (ha : a < L) (M : ℝ) :
    ∃ s ∈ Ico (0:ℝ) L, a < s ∧
      ENNReal.ofReal M < eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume := by
  obtain ⟨U,hu,⟨b⟩⟩ := below_lifetime hL ha
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (lifeG_on hk hs hd b)
  by_contra! h
  have he : (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) ≤
      ∫⁻ _s in Ico (0:ℝ) L, ENNReal.ofReal (max M B) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s j
    by_cases i : a < s
    · exact (h s j i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hj : s ∈ live σ Z := by rw [live_eq hk hs hd hp hL]; exact j
    rw [maximal_gradient hk hs hd hj]
    exact ENNReal.ofReal_le_ofReal (((le_abs_self _).trans
      (hb s ⟨j.1,(not_lt.mp i).trans hu.le⟩)).trans (le_max_right _ _))
  rw [maximal_continuation hk hs hd hp hL,lintegral_const,Measure.restrict_apply_univ] at he
  exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ico_lt_top)) he

end
end EAS.Mild
#print axioms EAS.Mild.maximal_gradient_unbounded

