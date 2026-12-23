import EASD.DensityHmTameProduct
import EASD.HomogeneousGradientOperator
import EASD.VectorHomogeneousInterpolation

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- The diagonal weak derivatives defining the divergence of a homogeneous velocity. -/
def divergenceCoefficient {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) (j : Fin n) :
    EAS.MixedSobolev.VelocitySpace n m ℝ :=
  homogeneousGradientCLM hm j (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)

/-- A top derivative of each divergence coefficient is an original top velocity
coordinate, followed by a norm-one component projection. -/
theorem divergenceCoefficient_top_bound {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) (B : ℝ)
    (hB : ∀ a : Fin (m + 1) → Fin n, ‖U.val.2 a‖ ≤ B) (j : Fin n)
    (a : Fin m → Fin n) : ‖(divergenceCoefficient hm U j).val.2 a‖ ≤ B := by
  change ‖(homogeneousGradientCLM hm j _).val.2 a‖ ≤ B
  rw [homogeneousGradientCLM_top]
  calc
    _ ≤ ‖(EuclideanSpace.proj j : Point n →L[ℝ] ℝ)‖ * ‖U.val.2 (Fin.cons j a)‖ :=
      EAS.MixedSobolev.mapHomogeneous_top_norm _ U _
    _ ≤ 1 * ‖U.val.2 (Fin.cons j a)‖ :=
      mul_le_mul_of_nonneg_right (euclidean_projection_norm_le_one j) (norm_nonneg _)
    _ ≤ B := by simpa using hB (Fin.cons j a)

/-- The manuscript's density-divergence estimate for the actual weak data.
A bounds the diagonal weak gradient classes; B bounds the original top velocity
coordinates. No global L2 condition on velocity is used. -/
theorem exists_density_divergence_Hm_estimate {n m : ℕ} [NeZero n] (hm0 : 0 < m)
    (hm : (n : ℝ) < 2 * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : W^{m,2}(ℝ^n))
      (r : Lp ℝ ∞ (volume : Measure (Point n))),
      baseRepresentative R =ᵐ[volume] r →
      ∀ (U : EAS.MixedSobolev.VelocitySpace n (m + 1) (Point n)) (A B : ℝ),
      0 ≤ A → 0 ≤ B →
      (∀ j : Fin n, ‖homogeneousGradientBaseCLM hm j
        (EAS.MixedSobolev.mapHomogeneous (EuclideanSpace.proj j) U)‖ ≤ A) →
      (∀ a : Fin (m + 1) → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∃ Q : W^{m,2}(ℝ^n),
        baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative R x *
          ∑ j : Fin n, (divergenceCoefficient hm U j).val.1 x) ∧
        ‖Q‖ ≤ C * (A * ‖R‖ + ‖r‖ * B) := by
  classical
  obtain ⟨K, hK, hprod⟩ := exists_density_Hm_tame_product (n := n) hm0 hm
  refine ⟨n * K, mul_nonneg (Nat.cast_nonneg n) hK, fun R r hr U A B hA hB hgrad htop => ?_⟩
  have he (j : Fin n) : ∃ Q : W^{m,2}(ℝ^n),
      baseRepresentative Q =ᵐ[volume] (fun x => baseRepresentative R x *
        (divergenceCoefficient hm U j).val.1 x) ∧
      ‖Q‖ ≤ K * (A * ‖R‖ + ‖r‖ * B) := by
    obtain ⟨Q, hq, hn⟩ := hprod R r hr (divergenceCoefficient hm U j) B hB
      (divergenceCoefficient_top_bound hm U B htop j)
    refine ⟨Q, hq, hn.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hK
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg R)
    change ‖(homogeneousGradientCLM hm j _).val.1‖ ≤ A
    rw [homogeneousGradientCLM_base]
    exact hgrad j
  choose Q hQ hn using he
  refine ⟨∑ j, Q j, ?_, ?_⟩
  · have hs : baseRepresentative (∑ j, Q j) =ᵐ[volume]
        fun x => ∑ j, baseRepresentative (Q j) x := by
      simpa only [domainMeasure, Measure.restrict_univ] using baseRepresentative_sum_ae Q
    have hall : ∀ᵐ x ∂volume, ∀ j, baseRepresentative (Q j) x =
        baseRepresentative R x * (divergenceCoefficient hm U j).val.1 x :=
      Filter.eventually_all.mpr hQ
    filter_upwards [hs, hall] with x hsx hx
    rw [hsx, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hx j)
  · calc
      ‖∑ j, Q j‖ ≤ ∑ j, ‖Q j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, K * (A * ‖R‖ + ‖r‖ * B) := Finset.sum_le_sum (fun j _ => hn j)
      _ = (n * K) * (A * ‖R‖ + ‖r‖ * B) := by simp; ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.divergenceCoefficient
#print axioms EAS.HomogeneousInterpolation.divergenceCoefficient_top_bound
#print axioms EAS.HomogeneousInterpolation.exists_density_divergence_Hm_estimate
