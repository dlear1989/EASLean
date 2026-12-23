import EASD.MaximalFields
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
theorem maximal_gradient (j : t ∈ live σ Z) :
    eLpNorm (fderiv ℝ (lifeVel σ Z t)) ∞ volume = ENNReal.ofReal (lifeG σ Z t) := by
  obtain ⟨U,⟨c⟩,a⟩ := j
  rw [(life_fields_eq hk hs hd c a).2,lifeG_eq hk hs hd c a]
  let g := fderiv ℝ (c.vel t)
  have hc : Continuous g := (c.spaceV t).continuous_fderiv (by norm_num)
  have hb (x) : ‖g x‖ ≤ c.G t := by
    have h := (c.jet_le hk t x).1
    unfold EulerPath.uJet at h
    rw [pin_eq c.positive.le a] at h
    exact h
  rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
  have hu := eLpNormEssSup_le_of_ae_bound (μ:=volume) (Eventually.of_forall hb)
  refine le_antisymm hu ?_
  have hn := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  apply (ENNReal.ofReal_le_iff_le_toReal hn).mpr
  have he : (fun x => max ‖g x‖ (eLpNormEssSup g volume).toReal) =ᵐ[volume]
      (fun _ => (eLpNormEssSup g volume).toReal) := by
    filter_upwards [ae_le_eLpNormEssSup (f:=g) (μ:=volume)] with x hx
    apply max_eq_right
    simpa using ENNReal.toReal_mono hn hx
  unfold EulerPath.G EulerPath.uJet
  rw [pin_eq c.positive.le a]
  exact supSize_le fun x => max_eq_right_iff.mp
    (congrFun (Measure.eq_of_ae_eq he (hc.norm.max continuous_const) continuous_const) x)

theorem maximal_continuation (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ := by
  refine Eq.trans (lintegral_congr_ae ?_) (continuation_integral hk hs hd hp hL)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s j
  exact maximal_gradient hk hs hd ((live_eq hk hs hd hp hL).symm ▸ j : s ∈ live σ Z)

end
end EAS.Mild
#print axioms EAS.Mild.maximal_gradient
#print axioms EAS.Mild.maximal_continuation

