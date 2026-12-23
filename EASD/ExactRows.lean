import EASD.ExactWords
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

/-- Run the parabolic energy identity on a subset of rows. The forcing
is controlled by the sum of norms over all rows. -/
theorem selected_energy {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e)
    (A : Fin n → W^{1,∞}(ℝ^n)) (U : ι → W^{2,2}(ℝ^n))
    (X : ι → ℝ → DerivLp n 2 Set.univ) (V F : ι → DerivLp n 2 Set.univ)
    (t ε : ℝ) (hε : 0 ≤ ε)
    (hX : ∀ a, HasDerivAt (X a) (V a) t)
    (hbase : ∀ a, X a t = wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2) (U a)))
    (heq : ∀ a, V a = -(∑ j : Fin n, (A j).val (baseIndex n 1) •
      (lowerOrderCLM (by norm_num : 1 ≤ 2) (U a)).val (singleDerivIndex n j)) +
      ε • wkpLaplacianCLM (U a) + F a)
    (N : ℝ → ℝ) (hN : ∀ s, (∑ a, ‖X (e a) s‖ ^ 2) = N s ^ 2)
    (hn : 0 ≤ N t) :
    DifferentiableAt ℝ (fun s => N s ^ 2) t ∧
    deriv (fun s => N s ^ 2) t ≤
      (∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) * N t ^ 2 +
      2 * (∑ a, ‖F a‖) * N t := by
  classical
  constructor
  · rw [← show (fun s => ∑ a, ‖X (e a) s‖ ^ 2) = fun s => N s ^ 2 from funext hN]
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hX (e a)).norm_sq)).differentiableAt
  have hh := density_rows_temporal_energy_le A (fun i => U (e i))
    (fun i => X (e i)) (fun i => V (e i)) (fun i => F (e i)) t ε hε
    (fun i => hX (e i)) (fun i => hbase (e i)) (fun i => heq (e i))
  simp_rw [hN] at hh
  have hx (a : κ) : ‖X (e a) t‖ ≤ N t := by
    apply le_of_sq_le_sq _ hn
    rw [← hN]
    exact Finset.single_le_sum (s := Finset.univ) (fun b _ => sq_nonneg ‖X (e b) t‖) (Finset.mem_univ a)
  apply hh.trans
  rw [mul_assoc]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _)
  · exact fun a _ => mul_le_mul_of_nonneg_left (hx a) (norm_nonneg _)
  · exact fun _ _ _ => mul_nonneg (norm_nonneg _) hn

theorem selected_density_sq {m : ℕ} (R : W^{m+2,2}(ℝ^n)) :
    (∑ a : DerivIndex n m, ‖regularizedDensityBaseCLM (densityIndexJet a) R‖ ^ 2) =
      ‖lowerOrderCLM (by omega : m ≤ m+2) R‖ ^ 2 := by
  let S : W^{m,2}(ℝ^n) := lowerOrderCLM (by omega) R
  change _ = ‖S.val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro a _
  change ‖wkpBaseCoordinateCLM (lowerOrderCLM (by norm_num : 1 ≤ 2)
    (regularizedDensityRowCLM (densityIndexJet a) R))‖ ^ 2 = ‖S.val a‖ ^ 2
  rw [regularizedDensityRow_base,jetWord_densityIndexJet,
    wordCoordinateCLM_of_le a.toList a.toList_length_le,wkpCoordinateCLM_apply,derivIndexOfList_toList]

end
end EAS.UniformTime
#print axioms EAS.UniformTime.selected_energy
#print axioms EAS.UniformTime.selected_density_sq