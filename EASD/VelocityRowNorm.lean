import EASD.DensityEnergyIntegrated
import EASD.WeakVelocityEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

abbrev VectorL2 (n : ℕ) := Lp (Point n) 2 (volume : Measure (Point n))

def velocityRow {n : ℕ} (i : Fin n) (v : VectorL2 n) : DerivLp n 2 Set.univ :=
  wholeSpaceL2Equiv.symm ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).compLp v)

theorem velocityRow_sq_sum {n : ℕ} (v : VectorL2 n) :
    ∑ i : Fin n, ‖velocityRow i v‖ ^ 2 = ‖v‖ ^ 2 := by
  let f := fun i : Fin n => (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).compLp v
  have he (i : Fin n) : ‖velocityRow i v‖ = ‖f i‖ := wholeSpaceL2Equiv.symm.norm_map _
  simp only [he, ← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℝ) (f i) (f i))]
  apply integral_congr_ae
  have hf : ∀ᵐ x ∂volume, ∀ i : Fin n, f i x = v x i :=
    ae_all_iff.mpr (fun i => (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).coeFn_compLp v)
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]
  exact (PiLp.norm_sq_eq_of_L2 _ _).symm

theorem velocityRow_le {n : ℕ} (i : Fin n) (v : VectorL2 n) :
    ‖velocityRow i v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← velocityRow_sq_sum]
  exact Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg ‖velocityRow j v‖) (Finset.mem_univ i)

abbrev VelocityIndex (n k : ℕ) := (Fin (k+1) → Fin n) × Fin n

theorem velocityRows_energy {n k : ℕ} (U : VelocitySpace n (k+1) (Point n)) :
    ∑ p : VelocityIndex n k, ‖velocityRow p.2 (U.val.2 p.1)‖ ^ 2 = topWordEnergy U ^ 2 := by
  rw [Fintype.sum_prod_type, topWordEnergy, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Finset.sum_congr rfl fun a _ => velocityRow_sq_sum (U.val.2 a)

end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.velocityRow_sq_sum
#print axioms EAS.HomogeneousEmbedding.velocityRow_le
#print axioms EAS.HomogeneousEmbedding.velocityRows_energy
