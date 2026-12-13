import EAS.AlignmentContinuity
import EAS.SingularConvolutionTime

namespace EAS.AlignmentMoving

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The algebraic convolution expression is used only for continuity;
spatial differentiation elsewhere retains the velocity increment. -/
theorem convolution_expression {d : ℕ} {σ : ℝ} (ρ v : OriginSpace d →ᵇ ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ) (x : OriginSpace d) :
    EAS.AlignmentIntegrability.alignment σ ρ v x =
      EAS.SingularConvolution.convolution σ (ρ * v) x -
        v x * EAS.SingularConvolution.convolution σ ρ x := by
  have hprod : Integrable (ρ * v) :=
    hρ.mul_bdd v.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => v.norm_coe_le_norm y))
  have hiρ := EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ
    (fun y => ρ.norm_coe_le_norm y) x
  have hiprod := EAS.SingularConvolution.integrable_kernel_density hσ hdim hprod
    (fun y => (ρ * v).norm_coe_le_norm y) x
  have heq : (fun y => ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y) =
      fun y => ‖x - y‖ ^ (-σ) * (ρ * v) y - v x * (‖x - y‖ ^ (-σ) * ρ y) := by
    funext y
    simp only [BoundedContinuousFunction.mul_apply]
    ring
  dsimp only [EAS.AlignmentIntegrability.alignment, EAS.SingularConvolution.convolution]
  rw [heq, integral_sub hiprod (hiρ.const_mul (v x)), integral_const_mul]

/-- Spatial continuity of the actual alignment operator. -/
theorem continuous_alignment {d : ℕ} {σ : ℝ} (ρ v : OriginSpace d →ᵇ ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ) :
    Continuous (EAS.AlignmentIntegrability.alignment σ ρ v) := by
  have hprod : Integrable (ρ * v) :=
    hρ.mul_bdd v.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => v.norm_coe_le_norm y))
  have hCρ := EAS.SingularConvolutionContinuity.continuous_convolution hσ hdim hρ
    (fun y => ρ.norm_coe_le_norm y)
  have hCprod := EAS.SingularConvolutionContinuity.continuous_convolution hσ hdim hprod
    (fun y => (ρ * v).norm_coe_le_norm y)
  have heq : EAS.AlignmentIntegrability.alignment σ ρ v = fun x =>
      EAS.SingularConvolution.convolution σ (ρ * v) x -
        v x * EAS.SingularConvolution.convolution σ ρ x :=
    funext (convolution_expression ρ v hσ hdim hρ)
  rw [heq]
  exact hCprod.sub (v.continuous.mul hCρ)

/-- Joint continuity along moving positions. The density converges in
L1 and C_b, velocity in C_b, and the spatial point may move continuously. -/
theorem tendsto_moving {d : ℕ} {α : Type*} {l : Filter α} {σ : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ v : α → (OriginSpace d →ᵇ ℝ)) (ρ₀ v₀ : OriginSpace d →ᵇ ℝ)
    (X : α → OriginSpace d) (x₀ : OriginSpace d)
    (hρ : ∀ a, Integrable (ρ a)) (hρ₀ : Integrable ρ₀)
    (hρlim : Tendsto ρ l (𝓝 ρ₀)) (hvlim : Tendsto v l (𝓝 v₀))
    (hX : Tendsto X l (𝓝 x₀))
    (hL1 : Tendsto (fun a => ∫ y, |ρ a y - ρ₀ y|) l (𝓝 0)) :
    Tendsto (fun a => EAS.AlignmentIntegrability.alignment σ (ρ a) (v a) (X a)) l
      (𝓝 (EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x₀)) := by
  have hρD : Tendsto (fun a => ‖ρ a - ρ₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hρlim
  have hvD : Tendsto (fun a => ‖v a - v₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hvlim
  have hfirst : Tendsto (fun a => EAS.AlignmentIntegrability.alignment σ (ρ a) (v a) (X a) -
      EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ (X a)) l (𝓝 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall (fun a => by
      simpa only [Real.norm_eq_abs] using EAS.AlignmentContinuity.sub_bound (v a) v₀ hσ hdim (hρ a) hρ₀
        (fun y => (ρ a).norm_coe_le_norm y) (fun y => ρ₀.norm_coe_le_norm y)
        ‖ρ a - ρ₀‖ (fun y => (ρ a - ρ₀).norm_coe_le_norm y) (X a)))
    have hleft := (hvlim.norm.const_mul 2).mul
      ((hρD.mul_const (EAS.SingularConvolution.unitKernelMass d σ)).add hL1)
    have hright := (hvD.const_mul 2).mul_const
      (‖ρ₀‖ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ₀ y|)
    simpa only [mul_zero, zero_mul, add_zero, zero_add] using hleft.add hright
  have hbase := (continuous_alignment ρ₀ v₀ hσ hdim hρ₀).continuousAt.tendsto.comp hX
  have hsecond := hbase.sub_const (EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x₀)
  have htotal : Tendsto (fun a => EAS.AlignmentIntegrability.alignment σ (ρ a) (v a) (X a) -
      EAS.AlignmentIntegrability.alignment σ ρ₀ v₀ x₀) l (𝓝 0) := by
    convert hfirst.add hsecond using 1
    · funext a
      dsimp only [Function.comp_apply]
      ring
    · simp only [sub_self, zero_add]
  exact tendsto_sub_nhds_zero_iff.mp htotal


/-- Joint space-time continuity of alignment on a classical cylinder. -/
theorem continuousOn_joint {d : ℕ} {σ T : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ v : ℝ → (OriginSpace d →ᵇ ℝ))
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0)) :
    ContinuousOn (fun p : ℝ × OriginSpace d =>
      EAS.AlignmentIntegrability.alignment σ (ρ p.1) (v p.1) p.2)
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  let S := (Icc (0 : ℝ) T) ×ˢ (univ : Set (OriginSpace d))
  have hρS : ContinuousOn (fun p : ℝ × OriginSpace d => ρ p.1) S :=
    hρc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hvS : ContinuousOn (fun p : ℝ × OriginSpace d => v p.1) S :=
    hvc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hval : Tendsto (fun r : S => r.val.1) (𝓝 p) (𝓝[Icc 0 T] p.val.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.fst.continuousAt,
      Filter.Eventually.of_forall (fun r => r.property.1)⟩
  exact tendsto_moving hσ hdim (fun r : S => ρ r.val.1) (fun r : S => v r.val.1)
    (ρ p.val.1) (v p.val.1) (fun r : S => r.val.2) p.val.2
    (fun r => hρ r.val.1 r.property.1) (hρ p.val.1 p.property.1)
    hρS.domRestrict.continuousAt hvS.domRestrict.continuousAt
    continuous_subtype_val.snd.continuousAt ((hL1 p.val.1 p.property.1).comp hval)

end EAS.AlignmentMoving

#print axioms EAS.AlignmentMoving.tendsto_moving

#print axioms EAS.AlignmentMoving.continuousOn_joint
