import EAS.AlignmentIntegrability

namespace EAS.AlignmentContinuity

open MeasureTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The alignment integral needs only continuity and boundedness of
velocity for its absolute integrability, before spatial differentiation. -/
theorem integrable {d : ℕ} {σ M U : ℝ} {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : Continuous v) (hU : ∀ y, |v y| ≤ U) (x : OriginSpace d) :
    Integrable (fun y => ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y) := by
  have hb : ∀ᵐ y ∂volume, ‖v y - v x‖ ≤ 2 * U := by
    filter_upwards with y
    exact (norm_sub_le _ _).trans (by
      simpa only [Real.norm_eq_abs, two_mul] using add_le_add (hU y) (hU x))
  have hi := (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x).mul_bdd
    (hv.sub continuous_const).aestronglyMeasurable hb
  convert hi using 1
  funext y
  simp only [Pi.sub_apply]
  ring

/-- A spatially uniform alignment bound in terms of actual density norms. -/
theorem abs_bound {d : ℕ} {σ M U : ℝ} {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : Continuous v) (hU : ∀ y, |v y| ≤ U) (x : OriginSpace d) :
    |EAS.AlignmentIntegrability.alignment σ ρ v x| ≤
      (2 * U) * (M * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y|) := by
  have hU0 : 0 ≤ U := (abs_nonneg (v x)).trans (hU x)
  have hi := integrable hσ hdim hρ hM hv hU x
  have hk := (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ.abs
    (fun y => by simpa only [abs_abs] using hM y) x).const_mul (2 * U)
  have hb (y : OriginSpace d) : |v y - v x| ≤ 2 * U :=
    (abs_sub _ _).trans (by linarith [hU y, hU x])
  calc
    _ ≤ ∫ y, ‖‖x - y‖ ^ (-σ) * (v y - v x) * ρ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (2 * U) * (‖x - y‖ ^ (-σ) * |ρ y|) := by
      apply integral_mono hi.norm hk
      intro y
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - y)) (-σ))]
      calc
        _ ≤ ‖x - y‖ ^ (-σ) * (2 * U) * |ρ y| := by gcongr; exact hb y
        _ = _ := by ring
    _ = (2 * U) * ∫ y, ‖x - y‖ ^ (-σ) * |ρ y| := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (EAS.SingularConvolution.uniform_abs_bound hσ hdim hρ hM x) (by positivity)

/-- Bilinear stability of alignment, uniform in the spatial point. -/
theorem sub_bound {d : ℕ} {σ M₁ M₀ : ℝ}
    {ρ₁ ρ₀ : OriginSpace d → ℝ} (v₁ v₀ : OriginSpace d →ᵇ ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ₁ : Integrable ρ₁) (hρ₀ : Integrable ρ₀)
    (hM₁ : ∀ y, |ρ₁ y| ≤ M₁) (hM₀ : ∀ y, |ρ₀ y| ≤ M₀)
    (MD : ℝ) (hMD : ∀ y, |ρ₁ y - ρ₀ y| ≤ MD) (x : OriginSpace d) :
    |EAS.AlignmentIntegrability.alignment σ ρ₁ v₁ x -
      EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x| ≤
      (2 * ‖v₁‖) * (MD * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₁ y - ρ₀ y|) +
      (2 * ‖v₁ - v₀‖) * (M₀ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|) := by
  have h1 := integrable hσ hdim hρ₁ hM₁ v₁.continuous (fun y => v₁.norm_coe_le_norm y) x
  have h0 := integrable hσ hdim hρ₀ hM₀ v₀.continuous (fun y => v₀.norm_coe_le_norm y) x
  have hD := integrable hσ hdim (hρ₁.sub hρ₀) hMD v₁.continuous (fun y => v₁.norm_coe_le_norm y) x
  have hV := integrable hσ hdim hρ₀ hM₀ (v₁ - v₀).continuous
    (fun y => (v₁ - v₀).norm_coe_le_norm y) x
  have heq : (fun y => ‖x - y‖ ^ (-σ) * (v₁ y - v₁ x) * ρ₁ y -
      ‖x - y‖ ^ (-σ) * (v₀ y - v₀ x) * ρ₀ y) = fun y =>
      ‖x - y‖ ^ (-σ) * (v₁ y - v₁ x) * (ρ₁ y - ρ₀ y) +
      ‖x - y‖ ^ (-σ) * ((v₁ - v₀) y - (v₁ - v₀) x) * ρ₀ y := by
    funext y
    simp only [BoundedContinuousFunction.sub_apply]
    ring
  have hs := integral_sub h1 h0
  have ha := integral_add hD hV
  have hab : EAS.AlignmentIntegrability.alignment σ ρ₁ v₁ x -
      EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x =
      EAS.AlignmentIntegrability.alignment σ (fun y => ρ₁ y - ρ₀ y) v₁ x +
      EAS.AlignmentIntegrability.alignment σ ρ₀ (v₁ - v₀) x := by
    dsimp only [EAS.AlignmentIntegrability.alignment]
    rw [← hs, heq]
    simpa only [Pi.sub_apply, BoundedContinuousFunction.sub_apply] using ha
  rw [hab]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_bound hσ hdim (hρ₁.sub hρ₀) hMD v₁.continuous (fun y => v₁.norm_coe_le_norm y) x)
    (abs_bound hσ hdim hρ₀ hM₀ (v₁ - v₀).continuous
      (fun y => (v₁ - v₀).norm_coe_le_norm y) x))


/-- Continuity of alignment in the L1∩C_b density and C_b velocity
norms. This supplies the temporal source continuity needed by the PDE. -/
theorem tendsto_alignment {d : ℕ} {α : Type*} {l : Filter α} {σ : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ v : α → (OriginSpace d →ᵇ ℝ)) (ρ₀ v₀ : OriginSpace d →ᵇ ℝ)
    (hρ : ∀ a, Integrable (ρ a)) (hρ₀ : Integrable ρ₀)
    (hρlim : Tendsto ρ l (𝓝 ρ₀)) (hvlim : Tendsto v l (𝓝 v₀))
    (hL1lim : Tendsto (fun a => ∫ y, |ρ a y - ρ₀ y|) l (𝓝 0))
    (x : OriginSpace d) :
    Tendsto (fun a => EAS.AlignmentIntegrability.alignment σ (ρ a) (v a) x) l
      (𝓝 (EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun a => by
      simpa only [Real.norm_eq_abs] using sub_bound (v a) v₀ hσ hdim (hρ a) hρ₀
        (fun y => (ρ a).norm_coe_le_norm y) (fun y => ρ₀.norm_coe_le_norm y)
        ‖ρ a - ρ₀‖ (fun y => (ρ a - ρ₀).norm_coe_le_norm y) x)
  have hρD : Tendsto (fun a => ‖ρ a - ρ₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hρlim
  have hvD : Tendsto (fun a => ‖v a - v₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hvlim
  have hleft := (hvlim.norm.const_mul 2).mul
    ((hρD.mul_const (EAS.SingularConvolution.unitKernelMass d σ)).add hL1lim)
  have hright := (hvD.const_mul 2).mul_const
    (‖ρ₀‖ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|)
  simpa only [mul_zero, zero_mul, add_zero, zero_add] using hleft.add hright

end EAS.AlignmentContinuity

#print axioms EAS.AlignmentContinuity.sub_bound

#print axioms EAS.AlignmentContinuity.tendsto_alignment
