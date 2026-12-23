import EASD.DensityRadialSubsolution
import EASD.DensityGradientEquation
open SobolevSpace.Approximation
open MeasureTheory EAS.HomogeneousEmbedding
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

theorem mass_test {ζ f : Point n → ℝ} {U : Point n → Point n} (ε : ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    (hc : HasCompactSupport ζ) :
    (∫ x, ζ x * densityScalarEvolution ε f U (PDE.divergence U) x) =
    (∫ x, f x*fderiv ℝ ζ x (U x)) + ε*(∫ x, f x*Δ ζ x) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hAdv : Continuous (fun x => fderiv ℝ f x (U x)) :=
    ((hf1.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hU.continuous
  have hdiv : Continuous (PDE.divergence U) := by
    apply continuous_finsetSum
    intro j _
    exact ((EuclideanSpace.proj j).contDiff.comp hU).continuous_partialDeriv j
  have hiT := density_cutoff_mul_integrable hζ.continuous
    (hAdv.add (hdiv.mul hf.continuous)) hc
  have hiL := density_cutoff_mul_integrable hζ.continuous
    (hf.laplacian (k := 0) (by norm_num)).continuous hc
  have he (x : Point n) : ζ x * densityScalarEvolution ε f U (PDE.divergence U) x =
      ε*(ζ x*Δ f x) - ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x) := by
    rw [densityScalarEvolution,smul_eq_mul]
    ring
  change Integrable (fun x => ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x)) at hiT
  simp_rw [he]
  rw [integral_sub (hiL.const_mul ε) hiT, integral_const_mul,
    density_cutoff_transport_by_parts hζ1 hf1 hU hc,
    density_cutoff_laplacian_by_parts hζ hf hc]
  ring

theorem mass_test_abs {ζ f : Point n → ℝ} {U : Point n → Point n}
    (hζ : ContDiff ℝ 2 ζ) (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    (hc : HasCompactSupport ζ) (hi : Integrable f) (hp : ∀ x, 0 ≤ f x)
    {a b M ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hgrad : ∀ x, ‖fderiv ℝ ζ x‖ ≤ a) (hlap : ∀ x, |Δ ζ x| ≤ b)
    (hvel : ∀ x, ‖U x‖ ≤ M) :
    |∫ x, ζ x * densityScalarEvolution ε f U (PDE.divergence U) x| ≤
      (a*M+ε*b)*(∫ x, f x) := by
  have aux {g : Point n → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g)
      (hd : ∀ x, ‖fderiv ℝ g x‖ ≤ a) (hl : ∀ x, |Δ g x| ≤ b) :
      (∫ x, g x * densityScalarEvolution ε f U (PDE.divergence U) x) ≤
        (a*M+ε*b)*(∫ x, f x) := by
    rw [mass_test ε hg hf hU hs]
    exact density_cutoff_error_bound hg hU.continuous hi hp a b M ε ha hε hd hl hvel
  apply abs_le'.mpr
  refine ⟨aux hζ hc hgrad hlap, ?_⟩
  have hh := aux hζ.neg hc.neg (fun x => by simpa [fderiv_neg] using hgrad x)
    (fun x => by change |Δ (-ζ) x| ≤ b; simpa [InnerProductSpace.laplacian_neg] using hlap x)
  simpa only [Pi.neg_apply,neg_mul,integral_neg] using hh

end
end EAS.Viscous
#print axioms EAS.Viscous.mass_test
#print axioms EAS.Viscous.mass_test_abs
