import EASD.CommonMass
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ} [NeZero n] {T ε σ : ℝ}

omit [NeZero n] in
theorem orderBound (hk : (n : ℝ) < 2 * k) : (n : ℝ) < 2 * (k+1 : ℕ) := by
  push_cast
  linarith

/-- Higher spatial regularity and the two order-zero weak equations.
The curves describe the same representatives as the classical equations. -/
structure Higher (hk : (n : ℝ) < 2 * k) (p : Slab n k σ ε T) where
  R : ℝ → W^{(k+1)+2,2}(ℝ^n)
  V : ℝ → W^{(k+1)+2,2}(ℝ^n)
  Q : ℝ → W^{k+1,2}(ℝ^n)
  cr : ContinuousOn R (Icc 0 T)
  trace : ∀ s ∈ Icc 0 T, lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (R s) = p.S s
  dt : ∀ s ∈ Ioo 0 T, HasDerivAt R (V s) s
  product : ∀ s ∈ Ioo 0 T, DensityDivergenceProduct (orderBound hk) (p.U s) (p.S s) (Q s)
  density : ∀ s ∈ Ioo 0 T, RegularizedDensityPDE
    (densityVelocityCoefficients (orderBound hk) (p.U s)) (R s) (V s) (Q s) ε
  velocity : ∀ s ∈ Ioo 0 T, PhysicalVelocityPDE (orderBound hk) σ p.U (p.S s) s ε
  du : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ p.U s
  high : ∀ s ∈ Ioo 0 T, ∃ W : VelocitySpace n (((k+1)+1)+2) (Pt n),
    (p.U s).val.1 = W.val.1

variable (hk : (n : ℝ) < 2 * k)

/-- Shared a priori time on the existing smooth lifespan. C is chosen
before the viscosity, solution, lifespan and common initial bound. -/
theorem common_time (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε T : ℝ}, 0 ≤ ε → ∀ p : Slab n k σ ε T,
      Higher hk p → ∀ A : ℝ, p.total 0 ≤ A →
      ∀ t ∈ Icc 0 T, t ≤ 1/(2*C*A) → p.total t ≤ 2*A := by
  obtain ⟨P,hP,hρ⟩ := physical_density_norm_integrated_continuous hk
  obtain ⟨Q,hQ,hv⟩ := velocity_manuscript (Nat.succ_pos k) (orderBound hk) hs hd
  obtain ⟨H,hH,hh⟩ := velocity_derivative_bounds hk
  obtain ⟨C,hC,h⟩ := common_comparison hk hP hQ hH
  refine ⟨C,hC,fun {ε T} hε p q => ?_⟩
  have hl := p.low_bounds hk hs hd hε
  apply h p.U p.S p.r p.g T p.cu p.cs p.cr p.cg (fun t ht => (hl t ht).2.1.le)
    (fun t ht => (hl t ht).2.2)
  · intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2
    have hx := hρ p.U q.R q.V q.Q 0 t ε ht.1 hε (p.cu.mono hsub) (q.cr.mono hsub)
      (fun s hst => q.dt s (hi hst))
      (fun s hst => by
        rw [q.trace s (Ioo_subset_Icc_self (hi hst))]
        exact q.product s (hi hst))
      (fun s hst => q.density s (hi hst))
    rw [q.trace t ht,q.trace 0 ⟨le_rfl,ht.1.trans ht.2⟩] at hx
    apply hx.trans
    apply le_of_eq
    congr 1
    apply intervalIntegral.integral_congr
    intro s hst
    rw [uIcc_of_le ht.1] at hst
    simp only [q.trace s (hsub hst)]
  · intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hi := Ioo_subset_Ioo (le_refl (0:ℝ)) ht.2
    exact hv p.U p.S p.r 0 t ε ht.1 hε (p.cu.mono hsub) (p.cs.mono hsub) (p.cr.mono hsub)
      (fun s hst => p.repS s (hsub hst)) (fun s hst => q.velocity s (hi hst))
      (fun s hst => q.du s (hi hst)) (fun s hst => q.high s (hi hst))
  · exact p.gradient_estimate hH hε (fun s hst =>
      hh (p.U s) (p.u s) (p.space s hst) (p.repU s (Ioo_subset_Icc_self hst)))

end
end EAS.UniformTime
#print axioms EAS.UniformTime.orderBound
#print axioms EAS.UniformTime.common_time
