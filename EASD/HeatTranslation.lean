import EASD.HeatFluxBound
open MeasureTheory EAS.MixedSobolev HeatEquation HeatEquation.WholeSpace Filter
open SobolevSpace.GraphSpace.Rellich
open scoped ENNReal Convolution Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

def TranslationContinuous (f : HeatLp n p F) : Prop :=
  Continuous (fun y => shiftLp p y f)

theorem finite_translation (hp : p ≠ ∞) (f : HeatLp n p F) : TranslationContinuous f :=
  continuous_const.compMeasurePreservingLp (continuous_translationContinuousMap (n := n))
    (fun y => measurePreserving_add_right volume y) hp

theorem uniform_translation (u : Lp F ∞ (volume : Measure (Point n)))
    (f : Point n → F) (hf : UniformContinuous f) (he : (u : Point n → F) =ᵐ[volume] f) :
    TranslationContinuous u := by
  have ha (y : Point n) : (shiftLp ∞ y u : Point n → F) =ᵐ[volume] fun x => f (x+y) :=
    by
      have hm : MeasurePreserving (fun x : Point n => x+y) volume volume :=
        measurePreserving_add_right volume y
      have hu : (shiftLp ∞ y u : Point n → F) =ᵐ[volume] fun x => u (x+y) :=
        Lp.coeFn_compMeasurePreserving u hm
      filter_upwards [hu, hm.quasiMeasurePreserving.ae he] with x hx h
      exact hx.trans h
  unfold TranslationContinuous
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hf (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun y z hy => ?_⟩
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_exponent_top]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ENNReal.toReal_ofReal (half_pos hε).le]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [Lp.coeFn_sub (shiftLp ∞ y u) (shiftLp ∞ z u), ha y, ha z] with x hx h1 h2
  rw [hx, Pi.sub_apply, h1, h2, ← dist_eq_norm]
  exact (hd (by simpa only [dist_add_left] using hy)).le

  exact Lp.aestronglyMeasurable _


theorem shift_zero (u : HeatLp n p F) : shiftLp p 0 u = u := by
  apply Lp.ext
  have he : ⇑(shiftLp p 0 u) =ᵐ[volume] fun x => u (x+0) :=
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume 0)
  simpa using he

def averageShift (K : Point n → ℝ) (a : ℝ) (u : HeatLp n p F) :=
  ∫ y, K y • shiftLp p (-(a • y)) u

theorem shift_integrable {K : Point n → ℝ} (hK : Integrable K)
    {u : HeatLp n p F} (hu : TranslationContinuous u) (a : ℝ) :
    Integrable (fun y => K y • shiftLp p (-(a • y)) u) := by
  unfold TranslationContinuous at hu
  have hc : Continuous (fun y : Point n => -(a • y)) := by fun_prop
  refine (hK.norm.mul_const ‖u‖).mono' (hK.aestronglyMeasurable.smul (hu.comp hc).aestronglyMeasurable) ?_
  filter_upwards [] with y
  simp only [norm_smul, LinearIsometry.norm_map, le_refl]

theorem averageShift_continuous {K : Point n → ℝ} (hK : Integrable K)
    {u : HeatLp n p F} (hu : TranslationContinuous u) :
    Continuous (fun a => averageShift K a u) := by
  unfold averageShift
  apply continuous_of_dominated (fun a => (shift_integrable hK hu a).aestronglyMeasurable)
    _ (hK.norm.mul_const ‖u‖)
  · filter_upwards [] with y
    unfold TranslationContinuous at hu
    have hc : Continuous (fun a : ℝ => -(a • y)) := by fun_prop
    exact (continuous_const (y := K y)).smul (hu.comp hc)
  · intro a
    filter_upwards [] with y
    simp only [norm_smul, LinearIsometry.norm_map, le_refl]

end
end EAS.Mild
#print axioms EAS.Mild.finite_translation
#print axioms EAS.Mild.uniform_translation
#print axioms EAS.Mild.shift_zero
#print axioms EAS.Mild.averageShift
#print axioms EAS.Mild.shift_integrable
#print axioms EAS.Mild.averageShift_continuous