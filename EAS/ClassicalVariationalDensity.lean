import EAS.MatrixLiouville
import EAS.ClassicalDensityCharacteristics

namespace EAS.ClassicalVariationalDensity

open MeasureTheory Set
open scoped Topology BigOperators BoundedContinuousFunction

/-- The coordinate matrix of the actual spatial velocity derivative. -/
noncomputable def coefficient {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (γ : ℝ → OriginSpace d)
    (s : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i j => ((EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv s (γ s))
    (EuclideanSpace.single j 1)) i

@[simp] theorem trace_coefficient {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (γ : ℝ → OriginSpace d) (s : ℝ) :
    (coefficient sol γ s).trace = EAS.ClassicalDensityCharacteristics.divergence sol s (γ s) := rfl

/-- The variational coefficient is continuous along every continuous curve,
with no extra PDE regularity assumption. -/
theorem continuousOn_coefficient {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (γ : ℝ → OriginSpace d)
    (hγ : ContinuousOn γ (Icc 0 T)) : ContinuousOn (coefficient sol γ) (Icc 0 T) := by
  have hDu := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  have he : Continuous (fun p : (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) × OriginSpace d =>
      p.1 p.2) := continuous_eval
  have hc := he.comp_continuousOn (hDu.continuousOn.prodMk hγ)
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
    (hc.clm_apply continuousOn_const)

/-- Density times the determinant of an actual solution of the matrix
variational equation is conserved. Identification of M with D_aX is
still required to call this the Jacobian of the constructed flow. -/
theorem density_times_det {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (γ : ℝ → OriginSpace d)
    (hγ : ContinuousOn γ (Icc 0 T))
    (hγd : ∀ s ∈ Ioo 0 T, HasDerivAt γ
      (EAS.ClassicalDensityCharacteristics.velocity sol s (γ s)) s)
    (M : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hM : ContinuousOn M (Icc 0 T)) (hinit : M 0 = 1)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt M (coefficient sol γ s * M s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    EAS.ClassicalDensityCharacteristics.density sol t (γ t) * (M t).det =
      EAS.ClassicalDensityCharacteristics.density sol 0 (γ 0) := by
  rw [EAS.ClassicalDensityCharacteristics.density_along_characteristic sol γ hγ hγd ht,
    EAS.MatrixLiouville.det_eq_exp_integral hM (continuousOn_coefficient sol γ hγ) hinit hd ht]
  simp only [trace_coefficient]
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end EAS.ClassicalVariationalDensity

#print axioms EAS.ClassicalVariationalDensity.continuousOn_coefficient
#print axioms EAS.ClassicalVariationalDensity.density_times_det
