import EASD.AlignmentNearRows

open MeasureTheory EAS.MixedSobolev SobolevSpace.Approximation SobolevSpace
open scoped ENNReal Sobolev
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)

omit [NeZero n] in
theorem shiftGraph_norm (y : Point n) (U : VelocitySpace n k ℝ) :
    ‖shiftGraph y U‖ = ‖U‖ := by
  have he : ‖(shiftGraph y U).val.2‖ = ‖U.val.2‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro a
      rw [shiftGraph_top]
      exact norm_le_pi_norm _ _
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro a
      rw [← shiftGraph_top y U a]
      exact norm_le_pi_norm _ _
  change max ‖(shiftGraph y U).val.1‖ ‖(shiftGraph y U).val.2‖ = max ‖U.val.1‖ ‖U.val.2‖
  rw [shiftGraph_base, he]

def nearGraphProduct (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (y : Point n × ℝ → Point n) (p : Point n × ℝ) :=
  shiftedGradientDensity hk0 hk U R i j (y p) (-p.1)

set_option maxHeartbeats 600000 in
theorem nearGraphProduct_integrable (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) {w : Point n → ℝ} {y : Point n × ℝ → Point n}
    (hw : Integrable w) (hy : Continuous y) :
    Integrable (fun p => w p.1 • nearGraphProduct hk0 hk U R i j y p) (segmentVolume n) := by
  let G := homogeneousGradientCLM hk i (mapHomogeneous (EuclideanSpace.proj j) U)
  let D := densityHomogeneousGraph R (densityBoundedClass hk R) (densityBoundedClass_ae hk R)
  let : SeminormedAddCommGroup (VelocitySpace n k ℝ →L[ℝ] VelocitySpace n k ℝ) := inferInstance
  let : NormedSpace ℝ (VelocitySpace n k ℝ →L[ℝ] VelocitySpace n k ℝ) := inferInstance
  let P := homogeneousProductCLM hk0 hk (standardMollifier n)
  have hg := (shiftGraph_continuous hk G).comp hy
  have hd := (shiftGraph_continuous hk D).comp
    (show Continuous (fun p : Point n × ℝ => -p.1) from continuous_fst.neg)
  have h : Continuous (nearGraphProduct hk0 hk U R i j y) :=
    (P.continuous.comp hg).clm_apply hd
  refine (segment_average_bound w hw _ h (‖P‖ * ‖G‖ * ‖D‖) ?_).1
  intro p
  have hB := P.le_opNorm₂ (shiftGraph (y p) G) (shiftGraph (-p.1) D)
  rw [shiftGraph_norm, shiftGraph_norm] at hB
  exact hB

def nearGraphAverage (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (w : Point n → ℝ) (y : Point n × ℝ → Point n) :=
  ∫ p, w p.1 • nearGraphProduct hk0 hk U R i j y p ∂segmentVolume n

def topProjection (a : Fin k → Fin n) :
    VelocitySpace n k ℝ →L[ℝ] Lp ℝ 2 (volume : Measure (Point n)) :=
  (ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.snd ℝ _ _).comp (graph n k ℝ).subtypeL)

theorem nearGraphAverage_top (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    (i j : Fin n) (a : Fin k → Fin n) {w : Point n → ℝ} {y : Point n × ℝ → Point n}
    (hw : Integrable w) (hy : Continuous y) :
    topProjection a (nearGraphAverage hk0 hk U R i j w y) =
      nearAverage hk0 hk U R i j a w y := by
  unfold nearGraphAverage
  rw [← (topProjection a).integral_comp_comm (nearGraphProduct_integrable hk0 hk U R i j hw hy)]
  simp only [map_smul]
  rfl

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.shiftGraph_norm
#print axioms EAS.HomogeneousInterpolation.nearGraphProduct_integrable
#print axioms EAS.HomogeneousInterpolation.nearGraphAverage_top
