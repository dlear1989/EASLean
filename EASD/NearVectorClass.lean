import EASD.NearGradientPhysical
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}

def nearVector (σ : ℝ) (ρ : Point n → ℝ) (u : Point n → Point n) (x : Point n) :=
  ∫ y, kernelForce (smoothNear σ) ρ u x y

theorem smoothNear_measurable (σ : ℝ) : Measurable (smoothNear (n := n) σ) :=
  (measurable_id.norm.pow_const _).mul (radialCutoff_contDiff _).continuous.measurable

theorem nearVector_measurable {ρ : Point n → ℝ} {u : Point n → Point n}
    (hr : Measurable ρ) (hu : Continuous u) :
    StronglyMeasurable (nearVector σ ρ u) := by
  apply StronglyMeasurable.integral_prod_right
  have hw : Measurable (fun p : Point n × Point n => smoothNear σ (p.1-p.2)) :=
    (smoothNear_measurable σ).comp (measurable_fst.sub measurable_snd)
  exact (hw.mul (hr.comp measurable_snd)).stronglyMeasurable.smul
    ((hu.comp continuous_snd).sub (hu.comp continuous_fst)).stronglyMeasurable

set_option maxHeartbeats 600000 in
theorem nearVector_class [NeZero n] (hs : 0 < σ) (hd : σ < n)
    {ρ : Point n → ℝ} {u : Point n → Point n} (hr : Measurable ρ) (hu : Continuous u)
    {A B : ℝ} (ha : ∀ x, |ρ x| ≤ A) (hb : ∀ x, ‖u x‖ ≤ B) :
    MemLp (nearVector σ ρ u) ∞ volume ∧
    ∀ x : Point n, Integrable (kernelForce (smoothNear σ) ρ u x) := by
  have hk := (smoothNear_integrable hs.le hd).1
  have hp := (abs_nonneg _).trans (ha 0)
  have he (x : Point n) :
      Integrable (kernelForce (smoothNear σ) ρ u x) ∧
      ‖nearVector σ ρ u x‖ ≤ (∫ z : Point n, ‖smoothNear σ z‖) * (A * (2*B)) := by
    have hm := (hk.norm.comp_sub_left x).mul_const (A * (2*B))
    have hle (y : Point n) : ‖kernelForce (smoothNear σ) ρ u x y‖ ≤
        ‖smoothNear σ (x-y)‖ * (A * (2*B)) := by
      rw [kernelForce,norm_smul,norm_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact mul_le_mul (ha y) (by linarith only [norm_sub_le (u y) (u x),hb y,hb x])
        (norm_nonneg _) hp
    have hi : Integrable (kernelForce (smoothNear σ) ρ u x) := by
      apply hm.mono' _ (Filter.Eventually.of_forall hle)
      exact (((smoothNear_measurable σ).comp (measurable_const.sub measurable_id)).mul hr).stronglyMeasurable.aestronglyMeasurable.smul
        (hu.sub continuous_const).aestronglyMeasurable
    refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
    have hh := integral_mono hi.norm hm hle
    rw [← integral_sub_left_eq_self (fun z : Point n => ‖smoothNear σ z‖) volume x, ← integral_mul_const]
    exact hh
  exact ⟨memLp_top_of_bound (nearVector_measurable hr hu).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x => (he x).2), fun x => (he x).1⟩

theorem nearVector_component {ρ : Point n → ℝ} {u : Point n → Point n}
    (x : Point n) (j : Fin n) (hi : Integrable (kernelForce (smoothNear σ) ρ u x)) :
    nearVector σ ρ u x j = nearScalar σ ρ (fun y => u y j) x := by
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj j
  change L (∫ y, kernelForce (smoothNear σ) ρ u x y) = _
  rw [← L.integral_comp_comm hi]
  unfold nearScalar kernelForce
  simp only [map_smul,map_sub,smul_eq_mul]
  rfl

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.smoothNear_measurable
#print axioms EAS.HomogeneousInterpolation.nearVector_measurable
#print axioms EAS.HomogeneousInterpolation.nearVector_class
#print axioms EAS.HomogeneousInterpolation.nearVector_component
