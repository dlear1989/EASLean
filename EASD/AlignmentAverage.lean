import EASD.AlignmentShiftContinuity
import EASD.AlignmentNear
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

def segmentVolume (n : ℕ) : Measure (Point n × ℝ) :=
  (volume : Measure (Point n)).prod (volume.restrict (Set.Icc (0:ℝ) 1))

omit [NeZero n] in
theorem segment_average_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Point n → ℝ) (hw : Integrable w) (g : Point n × ℝ → F)
    (hg : Continuous g) (B : ℝ) (hb : ∀ p, ‖g p‖ ≤ B) :
    Integrable (fun p => w p.1 • g p) (segmentVolume n) ∧
    ‖∫ p, w p.1 • g p ∂segmentVolume n‖ ≤ (∫ z, |w z|) * B := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)
  have hc : Integrable (fun _ : ℝ => B) ν := by
    exact continuousOn_const.integrableOn_Icc
  have hm := hw.abs.mul_prod hc
  have hj : Integrable (fun _ : ℝ => (1:ℝ)) ν := continuousOn_const.integrableOn_Icc
  have hw' : Integrable (fun p : Point n × ℝ => w p.1) (segmentVolume n) := by
    simpa only [mul_one, segmentVolume, ν] using hw.mul_prod hj
  have hle (p : Point n × ℝ) : ‖w p.1 • g p‖ ≤ |w p.1| * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb p) (abs_nonneg _)
  have hi := hm.mono' (hw'.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall hle)
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  have he := integral_mono hi.norm hm hle
  rw [integral_prod_mul (fun x => |w x|) (fun _ : ℝ => B)] at he
  simpa [ν, integral_const, Measure.real, segmentVolume, Pi.smul_apply] using he

def nearTopProduct (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) (y : Point n × ℝ → Point n) (p : Point n × ℝ) :=
  (shiftedGradientDensity hk0 hk U R i j (y p) (-p.1)).val.2 a

set_option maxHeartbeats 600000 in
theorem nearTopProduct_continuous (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) {y : Point n × ℝ → Point n} (hy : Continuous y) :
    Continuous (nearTopProduct hk0 hk U R i j a y) := by
  let G := homogeneousGradientCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U)
  let D := densityHomogeneousGraph R (densityBoundedClass hk R) (densityBoundedClass_ae hk R)
  have hg := (shiftGraph_continuous hk G).comp hy
  have hd := (shiftGraph_continuous hk D).comp
    (show Continuous (fun p : Point n × ℝ => -p.1) from continuous_fst.neg)
  have h := ((homogeneousProductCLM hk0 hk (standardMollifier n)).continuous.comp hg).clm_apply hd
  exact (continuous_apply a).comp h.subtype_val.snd

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.segment_average_bound
#print axioms EAS.HomogeneousInterpolation.nearTopProduct_continuous
