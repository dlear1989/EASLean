import EASD.BoundedHkInterpolation
import Mathlib.Analysis.MeanInequalities
import PDE.Analysis.MeasureTheory.LpNorm

open MeasureTheory SobolevSpace.GagliardoNirenberg
open scoped ENNReal

namespace EAS.HomogeneousInterpolation

/-- The complementary derivative orders j and k-j have exactly the Hölder
exponents that multiply into L², including the endpoint infinity exponent. -/
theorem complementary_derivative_exponents {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    ENNReal.HolderTriple (derivativeExponent k j) (derivativeExponent k (k - j)) 2 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  simp only [derivativeExponent, inv_inv]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have heq : (j : ℝ) / (2 * k) + ((k - j : ℕ) : ℝ) / (2 * k) = 1 / 2 := by
    rw [Nat.cast_sub hj]
    field_simp
    ring
  rw [heq, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- The two complementary geometric interpolation factors give the tame
endpoint combination, with no division by a norm and including zero endpoints. -/
theorem mixed_geometric_le_tame {A B C D θ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (A ^ (1 - θ) * B ^ θ) * (C ^ θ * D ^ (1 - θ)) ≤ A * D + C * B := by
  have hid : (A ^ (1 - θ) * B ^ θ) * (C ^ θ * D ^ (1 - θ)) =
      (A * D) ^ (1 - θ) * (C * B) ^ θ := by
    rw [Real.mul_rpow hA hD, Real.mul_rpow hC hB]
    ring
  rw [hid]
  exact (Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ0
    (mul_nonneg hA hD) (mul_nonneg hC hB) (by ring)).trans
      (add_le_add (mul_le_of_le_one_left (mul_nonneg hA hD) (by linarith))
        (mul_le_of_le_one_left (mul_nonneg hC hB) hθ1))

/-- Hölder plus the homogeneous interpolation bounds gives an L² tame product
estimate. This analytic step does not assume either original field belongs to
L²; only the indicated derivative representatives have finite endpoint norms. -/
theorem tame_product_of_interpolation {n : ℕ} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 2]
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) (hg : MemLp g q volume)
    {A B D E K θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hF : lpNorm f p volume ≤ K * (A ^ (1 - θ) * B ^ θ))
    (hG : lpNorm g q volume ≤ K * (D ^ θ * E ^ (1 - θ))) :
    MemLp (fun x => f x * g x) 2 volume ∧
      lpNorm (fun x => f x * g x) 2 volume ≤ K ^ 2 * (A * E + D * B) := by
  refine ⟨hf.mul hg, ?_⟩
  calc
    _ ≤ lpNorm f p volume * lpNorm g q volume := lpNorm_mul_le hf hg
    _ ≤ (K * (A ^ (1 - θ) * B ^ θ)) * (K * (D ^ θ * E ^ (1 - θ))) :=
      mul_le_mul hF hG lpNorm_nonneg
        (mul_nonneg hK (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)))
    _ = K ^ 2 * ((A ^ (1 - θ) * B ^ θ) * (D ^ θ * E ^ (1 - θ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mixed_geometric_le_tame hA hB hD hE hθ0 hθ1) (sq_nonneg K)

/-- The derivative-order version used term by term in D^{k-1}(v·grad w).
The outstanding homogeneous GN theorem supplies hF and hG for the original
velocity; the Hölder and tame conversion are fully proved here. -/
theorem tame_complementary_derivative_product {n k j : ℕ} (hk : 0 < k) (hj : j ≤ k)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (derivativeExponent k j) volume)
    (hg : MemLp g (derivativeExponent k (k - j)) volume)
    {A B D E K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hF : lpNorm f (derivativeExponent k j) volume ≤ K * (A ^ (1 - (j : ℝ) / k) * B ^ ((j : ℝ) / k)))
    (hG : lpNorm g (derivativeExponent k (k - j)) volume ≤ K * (D ^ ((j : ℝ) / k) * E ^ (1 - (j : ℝ) / k))) :
    MemLp (fun x => f x * g x) 2 volume ∧
      lpNorm (fun x => f x * g x) 2 volume ≤ K ^ 2 * (A * E + D * B) := by
  let := complementary_derivative_exponents hk hj
  exact tame_product_of_interpolation hf hg hA hB hD hE hK
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast hj)) hF hG

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.complementary_derivative_exponents
#print axioms EAS.HomogeneousInterpolation.mixed_geometric_le_tame
#print axioms EAS.HomogeneousInterpolation.tame_product_of_interpolation
#print axioms EAS.HomogeneousInterpolation.tame_complementary_derivative_product
