import EASD.DensityVelocityTrace

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology ENNReal

namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 2000000

/-- The manuscript W11 estimate expressed with bounds on the true velocity
Jacobian and Hessian. The dimensional constants are explicit. -/
theorem physical_density_W11_hessian_bound {n : ℕ}
    (R : Point n × ℝ → ℝ) (U : ℝ → Point n → Point n)
    (g : ℝ → Lp (Point n) 1 (volume : Measure (Point n)))
    (r : ℝ → Lp ℝ 1 (volume : Measure (Point n)))
    (A B M : ℝ → ℝ) {I : Set ℝ} {a b ε : ℝ}
    (hI : IsOpen I) (hinterval : Set.Icc a b ⊆ I) (hab : a ≤ b) (hε : 0 ≤ ε)
    (hR : ContDiff ℝ 3 R) (hU : ∀ s ∈ I, ContDiff ℝ 2 (U s))
    (hg : ContinuousOn g (Set.Icc a b)) (hr : ContinuousOn r (Set.Icc a b))
    (hgrep : ∀ s ∈ I, (g s : Point n → Point n) =ᵐ[volume] gradient (fun y => R (y,s)))
    (hrrep : ∀ s ∈ I, (r s : Point n → ℝ) =ᵐ[volume] (fun y => R (y,s)))
    (hA : ContinuousOn A (Set.Icc a b)) (hB : ContinuousOn B (Set.Icc a b))
    (hM : ContinuousOn M (Set.Icc a b))
    (hA0 : ∀ s ∈ I, 0 ≤ A s) (hB0 : ∀ s ∈ I, 0 ≤ B s) (hM0 : ∀ s ∈ I, 0 ≤ M s)
    (hAb : ∀ s ∈ I, ∀ x, ‖fderiv ℝ (U s) x‖ ≤ A s)
    (hBb : ∀ s ∈ I, ∀ x, ‖iteratedFDeriv ℝ 2 (U s) x‖ ≤ B s)
    (hMb : ∀ s ∈ I, ∀ x, ‖U s x‖ ≤ M s)
    (hpde : ∀ s ∈ I, ∀ x, HasDerivAt (fun t => R (x,t))
      (densityScalarEvolution ε (fun y => R (y,s)) (U s) (PDE.divergence (U s)) x) s) :
    ‖g b‖ ≤ ‖g a‖ + ∫ s in Set.Icc a b, (2+(n : ℝ))*A s*‖g s‖+(n : ℝ)*B s*‖r s‖ := by
  refine physical_density_W11_integrated R U g r (fun s => (2+(n : ℝ))*A s)
    (fun s => (n : ℝ)*B s) M hI hinterval hab hε hR hU hg hr hgrep hrrep
    (continuousOn_const.mul hA) (continuousOn_const.mul hB) hM ?_ ?_ hM0 ?_ ?_ hMb hpde
  · intro s hs
    exact mul_nonneg (by positivity) (hA0 s hs)
  · intro s hs
    exact mul_nonneg (Nat.cast_nonneg n) (hB0 s hs)
  · intro s hs x
    have hd := densityTraceCLM_bound (fderiv ℝ (U s) x)
    rw [← density_divergence_eq_trace (U s) x ((hU s hs).differentiable (by norm_num) x)] at hd
    have hh := add_le_add (mul_le_mul_of_nonneg_left (hAb s hs x) (by norm_num : (0 : ℝ) ≤ 2))
      (hd.trans (mul_le_mul_of_nonneg_left (hAb s hs x) (Nat.cast_nonneg n)))
    nlinarith only [hh]
  · intro s hs x
    exact (density_gradient_divergence_bound (hU s hs).contDiffAt).trans
      (mul_le_mul_of_nonneg_left (hBb s hs x) (Nat.cast_nonneg n))

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.physical_density_W11_hessian_bound
