import Mathlib
import EAS.OriginIntegral

namespace EAS.OriginCancellation

open MeasureTheory
open scoped BigOperators

/-- Sign of a coordinate integrand, including at the origin under
Lean's convention for division. -/
theorem coordinate_integrand_nonneg
    {d : ℕ} (j : Fin (d + 1)) (σ : ℝ)
    (u : OriginSpace d → OriginSpace d) (ρ : OriginSpace d → ℝ)
    (y : OriginSpace d)
    (hu : 0 ≤ y j * (u y) j) (hρ : 0 ≤ ρ y) :
    0 ≤ (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2)) := by
  exact div_nonneg (mul_nonneg hu hρ) (Real.rpow_nonneg (norm_nonneg y) _)

/-- The integral is nonnegative under almost-everywhere sign hypotheses.
Absolute integrability is provided separately by origin_coordinate_integrable. -/
theorem coordinate_integral_nonneg
    {d : ℕ} (j : Fin (d + 1)) (σ : ℝ)
    (u : OriginSpace d → OriginSpace d) (ρ : OriginSpace d → ℝ)
    (hu : ∀ᵐ y ∂volume, 0 ≤ y j * (u y) j)
    (hρ : ∀ᵐ y ∂volume, 0 ≤ ρ y) :
    0 ≤ ∫ y, (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2)) := by
  apply integral_nonneg_of_ae
  filter_upwards [hu, hρ] with y hy hρy
  exact coordinate_integrand_nonneg j σ u ρ y hy hρy

/-- Adding the two origin identities cancels exactly the longitudinal flux. -/
theorem combined_origin_derivative
    {d : ℕ} {a b : ℝ → ℝ} {t σ : ℝ}
    (I : Fin (d + 1) → ℝ)
    (ha : HasDerivAt a (-(a t)^2 - b t * a t + σ * I 0) t)
    (hb : HasDerivAt b (-σ * ∑ j, I j) t) :
    HasDerivAt (fun s => a s + b s)
      (-a t * (a t + b t) - σ * ∑ j : Fin d, I j.succ) t := by
  have hsum : (∑ j, I j) = I 0 + ∑ j : Fin d, I j.succ :=
    Fin.sum_univ_succ I
  have h := ha.add hb
  rw [hsum] at h
  convert h using 1 <;> ring

/-- The comparison inequality only needs the signs of transverse fluxes. -/
theorem combined_origin_inequality
    {d : ℕ} {a b : ℝ → ℝ} {t σ : ℝ}
    (I : Fin (d + 1) → ℝ) (hσ : 0 ≤ σ)
    (ha : HasDerivAt a (-(a t)^2 - b t * a t + σ * I 0) t)
    (hb : HasDerivAt b (-σ * ∑ j, I j) t)
    (htrans : ∀ j : Fin d, 0 ≤ I j.succ) :
    deriv (fun s => a s + b s) t + a t * (a t + b t) ≤ 0 := by
  rw [(combined_origin_derivative I ha hb).deriv]
  have hsum : 0 ≤ ∑ j : Fin d, I j.succ :=
    Finset.sum_nonneg (fun j _ => htrans j)
  linarith [mul_nonneg hσ hsum]

end EAS.OriginCancellation

#print axioms EAS.OriginCancellation.coordinate_integrand_nonneg
#print axioms EAS.OriginCancellation.coordinate_integral_nonneg
#print axioms EAS.OriginCancellation.combined_origin_derivative
#print axioms EAS.OriginCancellation.combined_origin_inequality
