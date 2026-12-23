import EASD.DensityDiffusionEnergy

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev InnerProductSpace

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The temporal estimate for any finite family of differentiated density rows.
Every row satisfies the actual transport-diffusion-source equation in L2;
the energy balance and the favorable diffusion sign are conclusions. -/
theorem density_rows_temporal_energy_le {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin n → W^{1,∞}(ℝ^n)) (U : ι → W^{2,2}(ℝ^n))
    (X : ι → ℝ → DerivLp n 2 Set.univ) (V F : ι → DerivLp n 2 Set.univ)
    (t ε : ℝ) (hε : 0 ≤ ε)
    (hX : ∀ a, HasDerivAt (X a) (V a) t)
    (hbase : ∀ a, X a t = wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) (U a)))
    (heq : ∀ a, V a = -(∑ j : Fin n, (A j).val (baseIndex n 1) •
      (lowerOrderCLM (by norm_num : 1 ≤ 2) (U a)).val (singleDerivIndex n j)) +
        ε • wkpLaplacianCLM (U a) + F a) :
    deriv (fun s => ∑ a : ι, ‖X a s‖ ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * (∑ a : ι, ‖X a t‖ ^ 2) +
        2 * ∑ a : ι, ‖F a‖ * ‖X a t‖ := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hX a).norm_sq)
  rw [hd.deriv]
  have hr (a : ι) := density_row_temporal_energy_le A (U a) (X a) (V a) (F a) t ε hε
    (hX a) (hbase a) (heq a)
  calc
    _ ≤ ∑ a : ι, ((∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * ‖X a t‖ ^ 2 +
        2 * ‖F a‖ * ‖X a t‖) := Finset.sum_le_sum (fun a _ => by have hh := hr a; rwa [(hX a).norm_sq.deriv] at hh)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_rows_temporal_energy_le
