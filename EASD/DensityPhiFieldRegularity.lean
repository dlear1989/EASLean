import EASD.DensityCutoffTime
import EASD.DensityPhiL1Continuity

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology ENNReal

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 800000

/-- The Phi field has its joint C2 regularity from the SAME C3 density,
not from a separately assumed regularized-gradient equation. -/
theorem densityPhiField_joint_contDiff {n : ℕ} {R : Point n × ℝ → ℝ} {δ : ℝ}
    (hR : ContDiff ℝ 3 R) (hδ : 0 < δ) :
    ContDiff ℝ 2 (fun p : ℝ × Point n => densityGradientPhiField R δ p.1 p.2) := by
  have hG : ContDiff ℝ 2 (fun p : Point n × ℝ => gradient (fun y => R (y,p.2)) p.1) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    apply (contDiffAt_piLp 2).mpr
    intro i
    simpa [gradient_apply_eq_partialDeriv, iteratedPartialDeriv] using
      contDiffAt_iteratedPartialDeriv_prod_spaceSlice [i] R 2 p hR.contDiffAt
  exact (densityGradientPhi_contDiff hδ).comp (hG.comp (contDiff_snd.prodMk contDiff_fst))

/-- The actual time derivative of the Phi field. -/
def densityPhiTimeDerivative {n : ℕ} (R : Point n × ℝ → ℝ) (δ : ℝ) (t : ℝ) (x : Point n) : ℝ :=
  fderiv ℝ (fun p : ℝ × Point n => densityGradientPhiField R δ p.1 p.2) (t,x) (1,0)

/-- Joint regularity supplies time differentiation at every fixed position. -/
theorem densityPhiField_hasDerivAt {n : ℕ} {R : Point n × ℝ → ℝ} {δ : ℝ}
    (hR : ContDiff ℝ 3 R) (hδ : 0 < δ) (t : ℝ) (x : Point n) :
    HasDerivAt (fun s => densityGradientPhiField R δ s x) (densityPhiTimeDerivative R δ t x) t := by
  exact ((densityPhiField_joint_contDiff hR hδ).differentiable (by norm_num) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Its actual time derivative is jointly continuous, providing the compact
support domination needed for differentiation under the spatial integral. -/
theorem densityPhiTimeDerivative_continuous {n : ℕ} {R : Point n × ℝ → ℝ} {δ : ℝ}
    (hR : ContDiff ℝ 3 R) (hδ : 0 < δ) :
    Continuous (fun p : ℝ × Point n => densityPhiTimeDerivative R δ p.1 p.2) := by
  exact (((densityPhiField_joint_contDiff hR hδ).fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := ((1,0) : ℝ × Point n)))).continuous

/-- Every spatial slice of the Phi field is genuinely C2. -/
theorem densityPhiField_contDiff_space {n : ℕ} {R : Point n × ℝ → ℝ} {δ : ℝ}
    (hR : ContDiff ℝ 3 R) (hδ : 0 < δ) (t : ℝ) :
    ContDiff ℝ 2 (densityGradientPhiField (n := n) R δ t) := by
  have hs : ContDiff ℝ 2 (fun x : Point n => (t,x)) := contDiff_const.prodMk contDiff_id
  have hh := (densityPhiField_joint_contDiff (n := n) hR hδ).comp hs
  convert! hh using 1

/-- Identification with the same L1 gradient class supplies spatial
integrability and equality of the Phi energy with its L1 functional. -/
theorem densityPhiField_L1_energy {n : ℕ} (R : Point n × ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) (g : Lp (Point n) 1 (volume : Measure (Point n)))
    (hg : (g : Point n → Point n) =ᵐ[volume] gradient (fun y => R (y,t))) :
    Integrable (densityGradientPhiField R δ t) ∧
      (∫ x, densityGradientPhiField R δ t x) = densityPhiIntegral δ g := by
  have he : (fun x => densityGradientPhi δ (g x)) =ᵐ[volume] densityGradientPhiField R δ t := by
    filter_upwards [hg] with x hx
    exact congrArg (densityGradientPhi δ) hx
  exact ⟨(integrable_congr he).mp (densityGradientPhi_integrable hδ.le (L1.integrable_coeFn g)),
    (integral_congr_ae he).symm⟩

/-- The physical density and its L1 class have the same mass norm. -/
theorem density_L1_representative {n : ℕ} (r : Lp ℝ 1 (volume : Measure (Point n)))
    (f : Point n → ℝ) (hr : (r : Point n → ℝ) =ᵐ[volume] f) :
    Integrable f ∧ (∫ x, |f x|) = ‖r‖ := by
  constructor
  · exact (integrable_congr hr).mp (L1.integrable_coeFn r)
  · rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    simp only [hx, Real.norm_eq_abs]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.densityPhiField_joint_contDiff
#print axioms EAS.HomogeneousEmbedding.densityPhiField_hasDerivAt
#print axioms EAS.HomogeneousEmbedding.densityPhiTimeDerivative_continuous
#print axioms EAS.HomogeneousEmbedding.densityPhiField_contDiff_space
#print axioms EAS.HomogeneousEmbedding.densityPhiField_L1_energy
#print axioms EAS.HomogeneousEmbedding.density_L1_representative
