import EASD.DensityFluxHm

open MeasureTheory
open scoped ENNReal Sobolev

namespace EAS.MixedSobolev
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The quadratic top-derivative norm over all ordered derivative words.
Repeated multiindices occur with their finite word multiplicities. -/
def topWordEnergy {n k : ℕ} (U : VelocitySpace n k F) : ℝ :=
  Real.sqrt (∑ a : Fin k → Fin n, ‖U.val.2 a‖ ^ 2)

set_option maxHeartbeats 800000 in
/-- The graph norm is controlled by LInfinity plus the quadratic norm of top
derivatives; the original function contributes no L² norm. -/
theorem velocity_norm_le_base_add_energy {n k : ℕ} (U : VelocitySpace n k F) :
    ‖U‖ ≤ ‖U.val.1‖ + topWordEnergy U := by
  dsimp only [topWordEnergy]
  have hE : 0 ≤ Real.sqrt (∑ a : Fin k → Fin n, ‖U.val.2 a‖ ^ 2) := Real.sqrt_nonneg _
  have hword (a : Fin k → Fin n) :
      ‖U.val.2 a‖ ≤ Real.sqrt (∑ b : Fin k → Fin n, ‖U.val.2 b‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (s := Finset.univ)
      (fun b _ => sq_nonneg ‖U.val.2 b‖) (Finset.mem_univ a)
  have htop : ‖U.val.2‖ ≤ Real.sqrt (∑ a : Fin k → Fin n, ‖U.val.2 a‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (x := U.val.2) hE).mpr hword
  change max ‖U.val.1‖ ‖U.val.2‖ ≤ _
  exact max_le (le_add_of_nonneg_right hE)
    (htop.trans (le_add_of_nonneg_left (norm_nonneg U.val.1)))

/-- The Hm flux bound in an explicit LInfinity-plus-top-energy convention.
The remaining comparison to unordered multiindices is only finite multiplicity. -/
theorem densityFluxHm_bound_top_energy {n m k : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hmk : m ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : DensitySpace n m) (U : VelocitySpace n k (Point n)),
      ‖densityFluxHmCLM hm hmk R U‖ ≤ C * ‖R.val.1‖ * (‖U.val.1‖ + topWordEnergy U) := by
  obtain ⟨C, hC, hbound⟩ := densityFluxHm_bound (n := n) (m := m) (k := k) hm hmk
  exact ⟨C, hC, fun R U => (hbound R U).trans
    (mul_le_mul_of_nonneg_left (velocity_norm_le_base_add_energy U)
      (mul_nonneg hC (norm_nonneg R.val.1)))⟩

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.velocity_norm_le_base_add_energy
#print axioms EAS.MixedSobolev.densityFluxHm_bound_top_energy
