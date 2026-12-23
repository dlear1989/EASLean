import EASD.ViscousTightness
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

theorem exterior_le_tail {R : ℝ} (hR : 0 < R) {f : Pt n → ℝ} (hi : Integrable f) :
    (∫ x in {x : Pt n | 2*R < ‖x‖}, |f x|) ≤ tailMass R f := by
  have hs : MeasurableSet {x : Pt n | 2*R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  rw [← integral_indicator hs]
  apply integral_mono (hi.abs.indicator hs) (tail_integrable _ hi)
  intro x
  dsimp only
  by_cases hx : 2*R < ‖x‖
  · rw [indicator_of_mem (show x ∈ {y | 2*R < ‖y‖} from hx),
      radialCutoff_eq_zero_of_le_norm hR hx.le,sub_zero,one_mul]
  rw [indicator_of_notMem (show x ∉ {y | 2*R < ‖y‖} from hx)]
  exact mul_nonneg (sub_nonneg.mpr (radialCutoff_le_one R x)) (abs_nonneg _)

theorem tail_distance {R : ℝ} (hR : 0 < R) {f g : Pt n → ℝ} {u v : Mass n}
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) {d : ℝ} 
    (h : ∀ x ∈ Metric.closedBall (0 : Pt n) (2*R), dist (f x) (g x) ≤ d) :
    dist u v ≤ d * volume.real (Metric.closedBall (0 : Pt n) (2*R)) +
      (tailMass R f + tailMass R g) := by
  let K := Metric.closedBall (0 : Pt n) (2*R)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hf := (density_L1_representative _ _ hu).1
  have hg := (density_L1_representative _ _ hv).1
  have hh := density_L1_representative (u-v) (f-g) ((Lp.coeFn_sub _ _).trans (hu.sub hv))
  rw [dist_eq_norm,← hh.2,← integral_add_compl hc.measurableSet hh.1.abs]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    intro x hx
    simpa only [Real.norm_eq_abs,abs_abs,Pi.sub_apply,Real.dist_eq] using h x hx
  have he : Kᶜ = {x : Pt n | 2*R < ‖x‖} := by ext x; simp [K]
  rw [he]
  refine le_trans ?_ (add_le_add (exterior_le_tail hR hf) (exterior_le_tail hR hg))
  rw [← integral_add hf.abs.integrableOn hg.abs.integrableOn]
  exact integral_mono hh.1.abs.integrableOn (hf.abs.integrableOn.add hg.abs.integrableOn)
    (fun x => abs_sub _ _)

end
end EAS.Mild
#print axioms EAS.Mild.exterior_le_tail
#print axioms EAS.Mild.tail_distance

