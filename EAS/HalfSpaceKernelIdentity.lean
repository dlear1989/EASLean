import EAS.ReflectedIntegration
import EAS.AlignmentContinuity

namespace EAS.HalfSpaceKernelIdentity

set_option maxHeartbeats 3200000

open MeasureTheory Set
open scoped BoundedContinuousFunction

variable {d : ℕ}
local notation "E" => OriginSpace d

/-- The subtype measure in the sign theorem is exactly restricted volume. -/
theorem integral_halfspace (j : Fin (d + 1)) (f : E → ℝ) :
    (∫ y : EAS.HalfSpaceKernelSource.Positive j, f y.val
      ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j) = ∫ y in {y : E | 0 < y j}, f y :=
  integral_subtype_comap (EAS.ReflectedIntegration.positive_measurable j) f

theorem integrable_halfspace (j : Fin (d + 1)) {f : E → ℝ} (hf : Integrable f) :
    Integrable (fun y : EAS.HalfSpaceKernelSource.Positive j => f y.val)
      (EAS.HalfSpaceKernelSource.halfSpaceVolume j) :=
  (integrableOn_iff_comap_subtypeVal (EAS.ReflectedIntegration.positive_measurable j)).mp hf.integrableOn

/-- For an even density the reflected damping coefficient equals the
actual whole-space singular convolution, with absolute integrability. -/
theorem damping_eq_convolution (j : Fin (d + 1)) {σ M : ℝ}
    (ρ : E → ℝ) (x : EAS.HalfSpaceKernelSource.Positive j)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (heven : ∀ y, ρ (EAS.reflectCoord j y) = ρ y) :
    Integrable (EAS.HalfSpaceKernelSource.dampingWeight j σ ρ x)
      (EAS.HalfSpaceKernelSource.halfSpaceVolume j) ∧
      (∫ y, EAS.HalfSpaceKernelSource.dampingWeight j σ ρ x y
        ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j) =
        EAS.SingularConvolution.convolution σ ρ x.val := by
  let f : E → ℝ := fun y => ‖x.val - y‖ ^ (-σ) * ρ y
  let g : E → ℝ := fun y =>
    (dist x.val y ^ (-σ) + dist x.val (EAS.reflectCoord j y) ^ (-σ)) * ρ y
  have hf : Integrable f := EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x.val
  have hr : Integrable (fun y => f (EAS.reflectCoord j y)) :=
    (EAS.ReflectedIntegration.reflection_measurePreserving j).integrable_comp_of_integrable hf
  have heq : g = fun y => f y + f (EAS.reflectCoord j y) := by
    funext y
    simp only [g, f, heven, dist_eq_norm]
    ring
  have hg : Integrable g := by rw [heq]; exact hf.add hr
  refine ⟨integrable_halfspace j hg, ?_⟩
  change (∫ y : EAS.HalfSpaceKernelSource.Positive j, g y.val
    ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j) = ∫ y, f y
  rw [integral_halfspace j g, heq, integral_add hf.integrableOn hr.integrableOn]
  exact (EAS.ReflectedIntegration.integral_pair j hf).symm


/-- The actual reflected alignment equation, obtained by changing
variables in the negative halfspace and using density/velocity parity.
Both damping and source are the genuine singular-kernel integrals. -/
theorem alignment_eq_reflected (j : Fin (d + 1)) {σ M : ℝ}
    (ρ : E → ℝ) (v : E →ᵇ ℝ) (x : EAS.HalfSpaceKernelSource.Positive j)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (heven : ∀ y, ρ (EAS.reflectCoord j y) = ρ y)
    (hodd : ∀ y, v (EAS.reflectCoord j y) = -v y) :
    EAS.AlignmentIntegrability.alignment σ ρ v x.val +
      EAS.SingularConvolution.convolution σ ρ x.val * v x.val =
        ∫ y : EAS.HalfSpaceKernelSource.Positive j,
          EAS.HalfSpaceKernelSource.sourceWeight j σ ρ x y * v y.val
          ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j := by
  let k : E → ℝ := fun y => dist x.val y ^ (-σ)
  let l : E → ℝ := fun y => dist x.val (EAS.reflectCoord j y) ^ (-σ)
  let fk : E → ℝ := fun y => k y * ρ y
  let fa : E → ℝ := fun y => k y * (v y - v x.val) * ρ y
  let gp : E → ℝ := fun y => (k y * (v y - v x.val) + l y * (-v y - v x.val)) * ρ y
  let gs : E → ℝ := fun y => (k y - l y) * v y * ρ y
  have hfk : Integrable fk := by
    simpa only [fk, k, dist_eq_norm] using
      EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x.val
  have hfr : Integrable (fun y => fk (EAS.reflectCoord j y)) :=
    (EAS.ReflectedIntegration.reflection_measurePreserving j).integrable_comp_of_integrable hfk
  have hfa : Integrable fa := by
    simpa only [fa, k, dist_eq_norm] using EAS.AlignmentContinuity.integrable hσ hdim hρ hM
      v.continuous (fun y => v.norm_coe_le_norm y) x.val
  have hfar : Integrable (fun y => fa (EAS.reflectCoord j y)) :=
    (EAS.ReflectedIntegration.reflection_measurePreserving j).integrable_comp_of_integrable hfa
  have hgp : gp = fun y => fa y + fa (EAS.reflectCoord j y) := by
    funext y
    simp only [gp, fa, k, l, heven, hodd]
    ring
  have hgs : Integrable gs := by
    have hi := (hfk.sub hfr).mul_bdd v.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => v.norm_coe_le_norm y))
    refine hi.congr (Filter.Eventually.of_forall ?_)
    intro y
    simp only [gs, fk, k, l, heven, Pi.sub_apply]
    ring
  have hAsplit : EAS.AlignmentIntegrability.alignment σ ρ v x.val =
      ∫ y : EAS.HalfSpaceKernelSource.Positive j, gp y.val
        ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j := by
    rw [integral_halfspace j gp, hgp, integral_add hfa.integrableOn hfar.integrableOn]
    simpa only [fa,k,dist_eq_norm,EAS.AlignmentIntegrability.alignment] using EAS.ReflectedIntegration.integral_pair j hfa
  have hD := damping_eq_convolution j ρ x hσ hdim hρ hM heven
  have hpaired := EAS.paired_alignment
    (μ := EAS.HalfSpaceKernelSource.halfSpaceVolume j)
    (fun y : EAS.HalfSpaceKernelSource.Positive j => k y.val)
    (fun y : EAS.HalfSpaceKernelSource.Positive j => l y.val)
    (fun y : EAS.HalfSpaceKernelSource.Positive j => v y.val)
    (fun y : EAS.HalfSpaceKernelSource.Positive j => ρ y.val) (v x.val)
    (integrable_halfspace j hgs) hD.1
  change (∫ y : EAS.HalfSpaceKernelSource.Positive j, gp y.val
      ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j) +
      (∫ y, EAS.HalfSpaceKernelSource.dampingWeight j σ ρ x y
        ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j) * v x.val =
      ∫ y : EAS.HalfSpaceKernelSource.Positive j, gs y.val
        ∂EAS.HalfSpaceKernelSource.halfSpaceVolume j at hpaired
  rw [← hAsplit, hD.2] at hpaired
  refine hpaired.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [gs, k, l, EAS.HalfSpaceKernelSource.sourceWeight]
  ring

end EAS.HalfSpaceKernelIdentity

#print axioms EAS.HalfSpaceKernelIdentity.damping_eq_convolution

#print axioms EAS.HalfSpaceKernelIdentity.alignment_eq_reflected
