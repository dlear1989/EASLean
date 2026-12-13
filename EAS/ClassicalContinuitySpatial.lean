import EAS.OriginWeakDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace EAS.ClassicalContinuitySpatial

open MeasureTheory
open scoped ContDiff BigOperators

/-- Spatial integration by parts for the divergence against an actual
compactly supported test. Compact support supplies all integrability
conditions; no decay or boundary-flux hypothesis is added. -/
theorem test_divergence {d : ℕ} (ψ : OriginSpace d → ℝ)
    (q : Fin (d + 1) → OriginSpace d → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hq : ∀ j, ContDiff ℝ 1 (q j)) :
    (∫ y, ψ y * ∑ j : Fin (d + 1),
      fderiv ℝ (q j) y (EuclideanSpace.single j 1)) =
      -(∫ y, ∑ j : Fin (d + 1),
        fderiv ℝ ψ y (EuclideanSpace.single j 1) * q j y) := by
  have hleft (j : Fin (d + 1)) : Integrable (fun y : OriginSpace d =>
      ψ y * fderiv ℝ (q j) y (EuclideanSpace.single j 1)) :=
    (hψ.continuous.mul (((hq j).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hc.mul_right
  have hright (j : Fin (d + 1)) : Integrable (fun y : OriginSpace d =>
      fderiv ℝ ψ y (EuclideanSpace.single j 1) * q j y) :=
    (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hq j).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single j 1)).mul_right
  have heq (j : Fin (d + 1)) :
      (∫ y, ψ y * fderiv ℝ (q j) y (EuclideanSpace.single j 1)) =
        -(∫ y, fderiv ℝ ψ y (EuclideanSpace.single j 1) * q j y) := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hright j) (hleft j)
      ((hψ.continuous.mul (hq j).continuous).integrable_of_hasCompactSupport hc.mul_right)
    · intro y _
      exact hψ.differentiable one_ne_zero y
    · intro y _
      exact (hq j).differentiable one_ne_zero y
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hleft j),
    integral_finsetSum _ (fun j _ => hright j)]
  simp_rw [heq]
  rw [Finset.sum_neg_distrib]

/-- Expansion of a continuous linear functional in the coordinate basis. -/
theorem linear_apply_eq_sum {d : ℕ} (L : OriginSpace d →L[ℝ] ℝ) (v : OriginSpace d) :
    L v = ∑ j : Fin (d + 1), L (EuclideanSpace.single j 1) * v j := by
  have hv : (∑ j : Fin (d + 1), v j • EuclideanSpace.single j 1) = v := by
    ext k
    simp [Pi.single_apply]
  calc
    L v = L (∑ j : Fin (d + 1), v j • EuclideanSpace.single j 1) := congrArg L hv.symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The spatial weak form of the classical continuity equation for the
physical density and velocity, still in the original Euclidean measure. -/
theorem test_density_flux {d : ℕ} (ψ ρ : OriginSpace d → ℝ)
    (u : OriginSpace d → OriginSpace d)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hρ : ContDiff ℝ 1 ρ) (hu : ContDiff ℝ 1 u) :
    (∫ y, ψ y * ∑ j : Fin (d + 1),
      fderiv ℝ (fun z => ρ z * (u z) j) y (EuclideanSpace.single j 1)) =
      -(∫ y, fderiv ℝ ψ y (u y) * ρ y) := by
  have hq (j : Fin (d + 1)) : ContDiff ℝ 1 (fun z => ρ z * (u z) j) :=
    hρ.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu)
  rw [test_divergence ψ (fun j z => ρ z * (u z) j) hψ hc hq]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [linear_apply_eq_sum]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end EAS.ClassicalContinuitySpatial

#print axioms EAS.ClassicalContinuitySpatial.test_density_flux
