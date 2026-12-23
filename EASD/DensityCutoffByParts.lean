import EASD.DensityGradientPhiPointwise
import PDE.Analysis.Integration.WeightedEnergyLimit
import PDE.DistributionTheory.TestFunction.IntegrationByParts

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A compact scalar weight times a continuous field is integrable. -/
theorem density_cutoff_mul_integrable {n : ℕ} {ζ f : Point n → ℝ}
    (hζ : Continuous ζ) (hf : Continuous f) (hc : HasCompactSupport ζ) :
    Integrable (fun x => ζ x*f x) :=
  (hζ.mul hf).integrable_of_hasCompactSupport hc.mul_right

/-- Compact support of the derivative of the weight also controls its
application to a variable velocity field. -/
theorem density_cutoff_transport_compact {n : ℕ} {ζ : Point n → ℝ}
    (hc : HasCompactSupport ζ) (U : Point n → Point n) :
    HasCompactSupport (fun x => fderiv ℝ ζ x (U x)) := by
  apply (hc.fderiv ℝ).mono
  intro x hx
  change fderiv ℝ ζ x ≠ 0
  intro he
  exact hx (show fderiv ℝ ζ x (U x) = 0 by rw [he]; rfl)

/-- Green's formula for the actual intrinsic Laplacian, with compact support
only on the weight. No spatial decay of the smooth density is imposed here. -/
theorem density_cutoff_laplacian_by_parts {n : ℕ} {ζ f : Point n → ℝ}
    (hζ : ContDiff ℝ 2 ζ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport ζ) :
    (∫ x, ζ x*Laplacian.laplacian f x) = ∫ x, f x*Laplacian.laplacian ζ x := by
  have hh := PDE.DistributionTheory.integral_mul_laplacian_eq f hζ hf hc
  have hζeq : PDE.laplacian ζ = Laplacian.laplacian ζ :=
    funext (fun x => hζ.contDiffAt.coordinate_laplacian_eq_laplacian)
  have hfeq : PDE.laplacian f = Laplacian.laplacian f :=
    funext (fun x => hf.contDiffAt.coordinate_laplacian_eq_laplacian)
  rw [hζeq, hfeq] at hh
  simpa only [mul_comm] using hh

/-- The conservative transport term transfers to the derivative of the cutoff.
This includes its actual divergence contribution. -/
theorem density_cutoff_transport_by_parts {n : ℕ} {ζ f : Point n → ℝ}
    {U : Point n → Point n} (hζ : ContDiff ℝ 1 ζ) (hf : ContDiff ℝ 1 f)
    (hU : ContDiff ℝ 1 U) (hc : HasCompactSupport ζ) :
    (∫ x, ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x)) =
      -(∫ x, f x*fderiv ℝ ζ x (U x)) := by
  have hDζ : Continuous (fun x => fderiv ℝ ζ x (U x)) :=
    ((hζ.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hU.continuous
  have hDf : Continuous (fun x => fderiv ℝ f x (U x)) :=
    ((hf.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hU.continuous
  have hdiv : Continuous (PDE.divergence U) := by
    apply continuous_finsetSum
    intro j _
    exact ((EuclideanSpace.proj j).contDiff.comp hU).continuous_partialDeriv j
  have hiD := density_cutoff_mul_integrable hζ.continuous hDf hc
  have hiq := density_cutoff_mul_integrable hζ.continuous (hdiv.mul hf.continuous) hc
  have hiζ : Integrable (fun x => f x*fderiv ℝ ζ x (U x)) :=
    (hf.continuous.mul hDζ).integrable_of_hasCompactSupport (density_cutoff_transport_compact hc U).mul_left
  change Integrable (fun x => ζ x*(PDE.divergence U x*f x)) at hiq
  have hibp := PDE.Analysis.integral_fderiv_apply_eq_neg_integral_mul_divergence (B := fun y => ζ y • U y) hf
    (hζ.smul hU) hc.smul_right
  have hdivB (x : Point n) : PDE.divergence (fun y => ζ y • U y) x =
      fderiv ℝ ζ x (U x)+ζ x*PDE.divergence U x :=
    PDE.Analysis.divergence_smul (hζ.differentiable one_ne_zero x) (hU.differentiable one_ne_zero x)
  have hiq' : Integrable (fun x => f x*(ζ x*PDE.divergence U x)) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hiq
  simp_rw [map_smul, smul_eq_mul, hdivB, mul_add] at hibp
  rw [integral_add hiζ hiq'] at hibp
  have hqeq : (∫ x, f x*(ζ x*PDE.divergence U x)) = ∫ x, ζ x*(PDE.divergence U x*f x) := by
    congr 1
    funext x
    ring
  rw [hqeq] at hibp
  simp_rw [mul_add]
  rw [integral_add hiD hiq]
  linarith only [hibp]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_cutoff_mul_integrable
#print axioms EAS.HomogeneousEmbedding.density_cutoff_transport_compact
#print axioms EAS.HomogeneousEmbedding.density_cutoff_laplacian_by_parts
#print axioms EAS.HomogeneousEmbedding.density_cutoff_transport_by_parts
