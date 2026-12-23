import EASD.DensityGradientPhiChain
import PDE.FDeriv.SpaceTime.Iterated
import PDE.FDeriv.PartialDeriv.Transport
import PDE.FDeriv.Laplacian.Intrinsic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The actual gradient is C2 whenever the density is C3 at the point. -/
theorem density_gradient_contDiffAt {n m : ℕ} {R : Point n → ℝ} {x : Point n}
    (hR : ContDiffAt ℝ (m+1 : ℕ) R x) : ContDiffAt ℝ m (gradient R) x := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  simpa only [gradient_apply_eq_partialDeriv] using contDiffAt_partialDeriv m hR i

/-- The time equation for the REAL gradient follows from the order-zero
scalar evolution equation and joint C2 regularity. It is not assumed. -/
theorem density_gradient_hasDerivAt_of_equation {n : ℕ}
    (R : Point n × ℝ → ℝ) (V : Point n → ℝ) (x : Point n) (t : ℝ)
    (hR : ContDiffAt ℝ 2 R (x,t))
    (heq : ∀ᶠ y in nhds x, HasDerivAt (fun s => R (y,s)) (V y) t) :
    HasDerivAt (fun s => gradient (fun y => R (y,s)) x) (gradient V x) t := by
  have hc (i : Fin n) : HasDerivAt
      (fun s => (gradient (fun y => R (y,s)) x) i) ((gradient V x) i) t := by
    simpa only [gradient_apply_eq_partialDeriv, iteratedPartialDeriv] using
      hasDerivAt_iteratedPartialDeriv_of_equation [i] R V x t hR heq
  have hp := hasDerivAt_pi.mpr hc
  have hv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hp
  exact hv

/-- A derivative coordinate of a Euclidean-valued field is the derivative
of its coordinate function, with the original vector derivative retained. -/
theorem density_vector_fderiv_apply {n d : ℕ} {g : Point d → Point n} {x : Point d}
    (hg : DifferentiableAt ℝ g x) (v : Point d) (i : Fin n) :
    (fderiv ℝ g x v) i = fderiv ℝ (fun y => g y i) x v := by
  have hh := (EuclideanSpace.proj i).hasFDerivAt.comp x hg.hasFDerivAt
  change HasFDerivAt (fun y => g y i) _ x at hh
  rw [hh.fderiv]
  rfl

/-- The transpose velocity-gradient term is the adjoint of the true derivative. -/
theorem density_adjoint_gradient_apply {n : ℕ} (L : Point n →L[ℝ] Point n)
    (z : Point n) (i : Fin n) :
    (L.adjoint z) i = inner ℝ z (L (EuclideanSpace.single i 1)) := by
  rw [← EuclideanSpace.inner_basisFun_real (Fin n) (L.adjoint z) i,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.basisFun_apply]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_gradient_contDiffAt
#print axioms EAS.HomogeneousEmbedding.density_gradient_hasDerivAt_of_equation
#print axioms EAS.HomogeneousEmbedding.density_vector_fderiv_apply
#print axioms EAS.HomogeneousEmbedding.density_adjoint_gradient_apply
