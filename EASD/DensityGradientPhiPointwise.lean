import EASD.DensityGradientPhiSources

open MeasureTheory EAS.MixedSobolev PDE
open scoped InnerProductSpace Gradient Topology

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The Phi field is built from the true spatial gradient of the density. -/
def densityGradientPhiField {n : ℕ} (R : Point n × ℝ → ℝ) (δ : ℝ)
    (t : ℝ) (x : Point n) : ℝ := densityGradientPhi δ (gradient (fun y => R (y,t)) x)

/-- The pointwise Phi inequality is deduced from the scalar PDE, with all
Jacobian, product, chain and diffusion terms already justified. -/
theorem density_gradient_phi_pointwise {n : ℕ} (R : Point n × ℝ → ℝ)
    (U : Point n → Point n) (q : Point n → ℝ) (x : Point n) (t ε δ : ℝ)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hjoint : ContDiffAt ℝ 2 R (x,t))
    (hspace : ContDiffAt ℝ 3 (fun y => R (y,t)) x)
    (hU : DifferentiableAt ℝ U x) (hq : DifferentiableAt ℝ q x)
    (hpde : ∀ᶠ y in nhds x, HasDerivAt (fun s => R (y,s))
      (densityScalarEvolution ε (fun z => R (z,t)) U q y) t) :
    deriv (fun s => densityGradientPhiField R δ s x) t +
      fderiv ℝ (densityGradientPhiField R δ t) x (U x) + q x*densityGradientPhiField R δ t x -
      ε*Laplacian.laplacian (densityGradientPhiField R δ t) x ≤
      (2*‖fderiv ℝ U x‖+|q x|)*densityGradientPhiField R δ t x +
        |R (x,t)| * ‖gradient q x‖ := by
  have ht := density_gradient_equation_from_pde R U q x t ε hjoint hspace hU hq hpde
  have hg := density_gradient_contDiffAt (m := 2) hspace
  have hc := densityGradientPhi_transport_diffusion hδ hε (U x) hg ht
  have hs := densityGradientPhi_source_le hδ (fderiv ℝ U x).adjoint
    (gradient (fun y => R (y,t)) x) (gradient q x) (q x) (R (x,t))
  have he : densityGradientEvolution ε (fun y => R (y,t)) U q x +
      fderiv ℝ (gradient (fun y => R (y,t))) x (U x) -
      ε • Laplacian.laplacian (gradient (fun y => R (y,t))) x =
      -((fderiv ℝ U x).adjoint (gradient (fun y => R (y,t)) x)) -
      q x • gradient (fun y => R (y,t)) x - R (x,t) • gradient q x := by
    unfold densityGradientEvolution
    abel
  rw [he] at hc
  simp only [ContinuousLinearMap.adjoint.norm_map] at hs
  change deriv (fun s => densityGradientPhiField R δ s x) t +
    fderiv ℝ (densityGradientPhiField R δ t) x (U x) -
    ε*Laplacian.laplacian (densityGradientPhiField R δ t) x ≤ _ at hc
  change _ ≤ (2*‖fderiv ℝ U x‖+|q x|)*densityGradientPhiField R δ t x + |R (x,t)| * ‖gradient q x‖ at hs
  unfold densityGradientPhiField at hc hs ⊢
  linarith only [hc, hs]

/-- The divergence of a C2 velocity is C1, so its gradient needs no extra
regularity assumption beyond the actual velocity field. -/
theorem density_velocity_divergence_contDiffAt {n : ℕ} {U : Point n → Point n} {x : Point n}
    (hU : ContDiffAt ℝ 2 U x) : ContDiffAt ℝ 1 (PDE.divergence U) x := by
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_partialDeriv 1 ((EuclideanSpace.proj j).contDiff.contDiffAt.comp x hU) j

/-- The manuscript's genuine pointwise gradient estimate, q=div u, follows
from the order-zero physical density equation. -/
theorem density_gradient_phi_physical {n : ℕ} (R : Point n × ℝ → ℝ)
    (U : Point n → Point n) (x : Point n) (t ε δ : ℝ)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hjoint : ContDiffAt ℝ 2 R (x,t))
    (hspace : ContDiffAt ℝ 3 (fun y => R (y,t)) x) (hU : ContDiffAt ℝ 2 U x)
    (hpde : ∀ᶠ y in nhds x, HasDerivAt (fun s => R (y,s))
      (densityScalarEvolution ε (fun z => R (z,t)) U (PDE.divergence U) y) t) :
    deriv (fun s => densityGradientPhiField R δ s x) t +
      fderiv ℝ (densityGradientPhiField R δ t) x (U x) + PDE.divergence U x*densityGradientPhiField R δ t x -
      ε*Laplacian.laplacian (densityGradientPhiField R δ t) x ≤
      (2*‖fderiv ℝ U x‖+|PDE.divergence U x|)*densityGradientPhiField R δ t x +
        |R (x,t)| * ‖gradient (PDE.divergence U) x‖ :=
  density_gradient_phi_pointwise R U (PDE.divergence U) x t ε δ hδ hε hjoint hspace
    (hU.differentiableAt (by norm_num))
    (density_velocity_divergence_contDiffAt hU).differentiableAt_one hpde

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.density_gradient_phi_pointwise
#print axioms EAS.HomogeneousEmbedding.density_velocity_divergence_contDiffAt
#print axioms EAS.HomogeneousEmbedding.density_gradient_phi_physical
