import EASD.DensityCutoffByParts
import PDE.Analysis.Calculus.ParametricIntegral.CompactSupport

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 800000

/-- A pointwise conservative parabolic subsolution implies the tested spatial
inequality. Transport and diffusion boundary terms are conclusions of IBP. -/
theorem density_cutoff_subsolution_integral {n : ℕ} {ζ f D H : Point n → ℝ}
    {U : Point n → Point n} (A ε : ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    (hD : Continuous D) (hH : Continuous H) (hc : HasCompactSupport ζ)
    (hζ0 : ∀ x, 0 ≤ ζ x)
    (hpde : ∀ x, D x + (fderiv ℝ f x (U x)+PDE.divergence U x*f x) -
      ε*Laplacian.laplacian f x ≤ A*f x+H x) :
    (∫ x, ζ x*D x) ≤ A*(∫ x, ζ x*f x) + (∫ x, ζ x*H x) +
      (∫ x, f x*fderiv ℝ ζ x (U x)) + ε*(∫ x, f x*Laplacian.laplacian ζ x) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hAdv : Continuous (fun x => fderiv ℝ f x (U x)) :=
    ((hf1.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply hU.continuous
  have hdiv : Continuous (PDE.divergence U) := by
    apply continuous_finsetSum
    intro j _
    exact ((EuclideanSpace.proj j).contDiff.comp hU).continuous_partialDeriv j
  have hLap : Continuous (Laplacian.laplacian f) :=
    (hf.laplacian (k := 0) (by norm_num)).continuous
  have hiD := density_cutoff_mul_integrable hζ.continuous hD hc
  have hiT := density_cutoff_mul_integrable hζ.continuous
    (hAdv.add (hdiv.mul hf.continuous)) hc
  have hiL := density_cutoff_mul_integrable hζ.continuous hLap hc
  have hiF := density_cutoff_mul_integrable hζ.continuous hf.continuous hc
  have hiH := density_cutoff_mul_integrable hζ.continuous hH hc
  change Integrable (fun x => ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x)) at hiT
  have hpoint (x : Point n) : ζ x*D x + ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x) -
      ε*(ζ x*Laplacian.laplacian f x) ≤ A*(ζ x*f x)+ζ x*H x := by
    have hh := mul_le_mul_of_nonneg_left (hpde x) (hζ0 x)
    nlinarith only [hh]
  have hh := integral_mono ((hiD.add hiT).sub (hiL.const_mul ε)) ((hiF.const_mul A).add hiH) hpoint
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  rw [integral_sub (f := fun x => ζ x*D x + ζ x*(fderiv ℝ f x (U x)+PDE.divergence U x*f x)) (g := fun x => ε*(ζ x*Laplacian.laplacian f x)) (hiD.add hiT) (hiL.const_mul ε), integral_add hiD hiT,
    integral_add (hiF.const_mul A) hiH] at hh
  simp only [integral_const_mul] at hh
  rw [density_cutoff_transport_by_parts hζ1 hf1 hU hc,
    density_cutoff_laplacian_by_parts hζ hf hc] at hh
  linarith only [hh]

/-- A fixed compact weight permits differentiation of the actual spatial
integral, using joint continuity of the true time derivative. -/
theorem density_cutoff_hasDerivAt_integral {n : ℕ} {f D : ℝ → Point n → ℝ}
    {I : Set ℝ} {ζ : Point n → ℝ} (hI : IsOpen I) (hζ : Continuous ζ)
    (hc : HasCompactSupport ζ)
    (hf : ContinuousOn f.uncurry (I ×ˢ Set.univ))
    (hD : ContinuousOn D.uncurry (I ×ˢ Set.univ))
    (htime : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => f s x) (D t x) t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x, ζ x*f s x) (∫ x, ζ x*D t x) t := by
  apply PDE.hasDerivAt_integral_of_locally_uniform_compact_support
    (f := fun s x => ζ x*f s x) (D := fun s x => ζ x*D s x)
    (I := I) (K := tsupport ζ) hI hc
  · exact (hζ.comp continuous_snd).continuousOn.mul hf
  · exact (hζ.comp continuous_snd).continuousOn.mul hD
  · intro s hs x
    exact (htime s hs x).const_mul (ζ x)
  · intro s hs x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · exact ht

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_cutoff_subsolution_integral
#print axioms EAS.HomogeneousEmbedding.density_cutoff_hasDerivAt_integral
