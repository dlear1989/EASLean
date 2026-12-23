import EASD.RegularizedDensityEquation
import Mathlib.Analysis.ODE.Gronwall

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousInterpolation
open scoped ENNReal Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Young's inequality for finitely many energy rows, with the l1 sum of
source norms. It is valid even when the density energy vanishes. -/
theorem density_rows_young {ι : Type*} [Fintype ι] (f z : ι → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    2 * ∑ a, f a * z a ≤ (∑ a, z a ^ 2) + (∑ a, f a) ^ 2 := by
  have hy : 2 * ∑ a, f a * z a ≤ (∑ a, z a ^ 2) + ∑ a, f a ^ 2 := by
    calc
      _ = ∑ a, 2 * (f a * z a) := Finset.mul_sum _ _ _
      _ ≤ ∑ a, (z a ^ 2 + f a ^ 2) := Finset.sum_le_sum (fun a _ => by nlinarith only [sq_nonneg (z a - f a)])
      _ = _ := Finset.sum_add_distrib
  exact hy.trans (add_le_add le_rfl (Finset.sum_sq_le_sq_sum_of_nonneg (fun a _ => hf a)))

/-- A scalar differential bound derived from the order-zero density PDE.
It retains the verified source bound explicitly and is uniform in epsilon>=0. -/
theorem regularized_density_energy_young_from_pde {n m : ℕ}
    (A : Fin n → W^{1,∞}(ℝ^n)) (R : ℝ → W^{m+2,2}(ℝ^n))
    (V : W^{m+2,2}(ℝ^n)) (Q : W^{m,2}(ℝ^n))
    (W : JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (t ε : ℝ) (hε : 0 ≤ ε) (hR : HasDerivAt R V t)
    (hpde : RegularizedDensityPDE A (R t) V Q ε)
    (hcomm : DensityRowCommutator A (R t) W) :
    deriv (fun s => ∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R s)‖ ^ 2) t ≤
      ((∑ j : Fin n, ‖(A j).val (singleDerivIndex n j)‖) + 1) *
        (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t)‖ ^ 2) +
      ((∑ a : JetIndex n m, ‖W a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q‖) ^ 2 := by
  have he := regularized_density_energy_from_pde A R V Q W t ε hε hR hpde hcomm
  have hy := density_rows_young (fun a => ‖densityRowSource W Q a‖)
    (fun a => ‖regularizedDensityBaseCLM a (R t)‖) (fun _ => norm_nonneg _)
  have hs := densityRowSource_sum_bound W Q
  have hs0 : 0 ≤ ∑ a : JetIndex n m, ‖densityRowSource W Q a‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsq := pow_le_pow_left₀ hs0 hs 2
  nlinarith only [he, hy, hsq]

/-- Gronwall for the actual density energy follows from the ZERO-ORDER PDE
on a time interval. K and G bound the velocity coefficient and the already
estimated commutator/product source. No energy balance is assumed. -/
theorem regularized_density_gronwall_from_pde {n m : ℕ}
    (A : ℝ → Fin n → W^{1,∞}(ℝ^n)) (R V : ℝ → W^{m+2,2}(ℝ^n))
    (Q : ℝ → W^{m,2}(ℝ^n)) (W : ℝ → JetIndex n m → Lp ℝ 2 (volume : Measure (Point n)))
    (t₀ T ε K G : ℝ) (hε : 0 ≤ ε)
    (hcont : ContinuousOn R (Set.Icc t₀ T))
    (hR : ∀ t ∈ Set.Ico t₀ T, HasDerivAt R (V t) t)
    (hpde : ∀ t ∈ Set.Ico t₀ T, RegularizedDensityPDE (A t) (R t) (V t) (Q t) ε)
    (hcomm : ∀ t ∈ Set.Ico t₀ T, DensityRowCommutator (A t) (R t) (W t))
    (hK : ∀ t ∈ Set.Ico t₀ T, (∑ j : Fin n, ‖(A t j).val (singleDerivIndex n j)‖) + 1 ≤ K)
    (hG : ∀ t ∈ Set.Ico t₀ T,
      ((∑ a : JetIndex n m, ‖W t a‖) + (Fintype.card (JetIndex n m) : ℝ) * ‖Q t‖) ^ 2 ≤ G) :
    ∀ t ∈ Set.Icc t₀ T,
      (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t)‖ ^ 2) ≤
        gronwallBound (∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R t₀)‖ ^ 2) K G (t-t₀) := by
  let E : ℝ → ℝ := fun s => ∑ a : JetIndex n m, ‖regularizedDensityBaseCLM a (R s)‖ ^ 2
  have hc : ContinuousOn E (Set.Icc t₀ T) := by
    apply continuousOn_finsetSum
    intro a _
    exact (((regularizedDensityBaseCLM a).continuous.comp_continuousOn hcont).norm).pow 2
  have hd (t : ℝ) (ht : t ∈ Set.Ico t₀ T) : DifferentiableAt ℝ E t := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun (a : JetIndex n m) _ =>
      ((regularizedDensityBaseCLM a).hasFDerivAt.comp_hasDerivAt t (hR t ht)).norm_sq)
    exact hh.differentiableAt
  apply le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := deriv E) hc
  · intro t ht r hr
    exact (hd t ht).hasDerivAt.hasDerivWithinAt.liminf_right_slope_le hr
  · exact le_rfl
  · intro t ht
    have he := regularized_density_energy_young_from_pde (A t) R (V t) (Q t) (W t)
      t ε hε (hR t ht) (hpde t ht) (hcomm t ht)
    have he0 : 0 ≤ E t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (hK t ht) he0) (hG t ht))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_rows_young
#print axioms EAS.HomogeneousEmbedding.regularized_density_energy_young_from_pde
#print axioms EAS.HomogeneousEmbedding.regularized_density_gronwall_from_pde
