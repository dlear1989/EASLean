import EASD.DensityGradientTime
import PDE.Analysis.Calculus.Laplacian.Regularity

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The order-zero continuity equation in nonconservative form. When q=div u,
this is precisely epsilon Delta rho-u dot grad rho-rho div u. -/
def densityScalarEvolution {n : ℕ} (ε : ℝ) (R : Point n → ℝ)
    (U : Point n → Point n) (q : Point n → ℝ) (x : Point n) : ℝ :=
  ε • Laplacian.laplacian R x - fderiv ℝ R x (U x) - R x * q x

/-- The differentiated source, with the true gradient and true velocity
Jacobian, not separately chosen derivative fields. -/
def densityGradientEvolution {n : ℕ} (ε : ℝ) (R : Point n → ℝ)
    (U : Point n → Point n) (q : Point n → ℝ) (x : Point n) : Point n :=
  ε • Laplacian.laplacian (gradient R) x - fderiv ℝ (gradient R) x (U x) -
    (fderiv ℝ U x).adjoint (gradient R x) - q x • gradient R x - R x • gradient q x

/-- Differentiating the scalar order-zero continuity operator gives the
full gradient operator, including the transpose-Jacobian source. -/
theorem density_gradient_scalar_evolution {n : ℕ} (ε : ℝ)
    {R : Point n → ℝ} {U : Point n → Point n} {q : Point n → ℝ} {x : Point n}
    (hR : ContDiffAt ℝ 3 R x) (hU : DifferentiableAt ℝ U x) (hq : DifferentiableAt ℝ q x) :
    gradient (densityScalarEvolution ε R U q) x = densityGradientEvolution ε R U q x := by
  have hR2 : ContDiffAt ℝ 2 R x := hR.of_le (by norm_num)
  have hRd := hR.differentiableAt (by norm_num)
  have hG := density_gradient_contDiffAt (m := 2) hR
  have hGd := hG.differentiableAt (by norm_num)
  have hD := (hR2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hT := hD.clm_apply hU
  have hL := (hR.laplacian (k := 1) (by norm_num)).differentiableAt one_ne_zero
  ext j
  have hLj : partialDeriv j (Laplacian.laplacian R) x =
      (Laplacian.laplacian (gradient R) x) j := by
    rw [hG.laplacian_apply j]
    simp only [gradient_apply_eq_partialDeriv]
    exact InnerProductSpace.partialDeriv_laplacian_at j hR
  have hGj : (fderiv ℝ (gradient R) x (U x)) j = fderiv ℝ (partialDeriv j R) x (U x) := by
    rw [density_vector_fderiv_apply hGd]
    simp only [gradient_apply_eq_partialDeriv]
  have hAj : fderiv ℝ R x (partialDeriv j U x) = ((fderiv ℝ U x).adjoint (gradient R x)) j := by
    rw [density_adjoint_gradient_apply, inner_gradient_left]
    rfl
  rw [gradient_apply_eq_partialDeriv]
  change partialDeriv j (fun y => ε • Laplacian.laplacian R y - fderiv ℝ R y (U y) - R y*q y) x = _
  rw [partialDeriv_sub (f := fun y => ε • Laplacian.laplacian R y - fderiv ℝ R y (U y)) (g := fun y => R y*q y) ((hL.const_smul ε).sub hT) (hRd.mul hq),
    partialDeriv_sub (f := fun y => ε • Laplacian.laplacian R y) (g := fun y => fderiv ℝ R y (U y)) (hL.const_smul ε) hT, partialDeriv_const_smul,
    partialDeriv_fderiv_apply j hR2 hU, partialDeriv_mul hRd hq, hLj, hAj, ← hGj]
  simp [densityGradientEvolution, gradient_apply_eq_partialDeriv, mul_comm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The actual gradient equation follows from the actual scalar PDE on a
spatial neighborhood. Joint C2 regularity justifies time-space commutation. -/
theorem density_gradient_equation_from_pde {n : ℕ}
    (R : Point n × ℝ → ℝ) (U : Point n → Point n) (q : Point n → ℝ)
    (x : Point n) (t ε : ℝ) (hjoint : ContDiffAt ℝ 2 R (x,t))
    (hspace : ContDiffAt ℝ 3 (fun y => R (y,t)) x)
    (hU : DifferentiableAt ℝ U x) (hq : DifferentiableAt ℝ q x)
    (hpde : ∀ᶠ y in nhds x, HasDerivAt (fun s => R (y,s))
      (densityScalarEvolution ε (fun z => R (z,t)) U q y) t) :
    HasDerivAt (fun s => gradient (fun y => R (y,s)) x)
      (densityGradientEvolution ε (fun y => R (y,t)) U q x) t := by
  have hh := density_gradient_hasDerivAt_of_equation R
    (densityScalarEvolution ε (fun y => R (y,t)) U q) x t hjoint hpde
  rwa [density_gradient_scalar_evolution ε hspace hU hq] at hh

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_gradient_scalar_evolution
#print axioms EAS.HomogeneousEmbedding.density_gradient_equation_from_pde
