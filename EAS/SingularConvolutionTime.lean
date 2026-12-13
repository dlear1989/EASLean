import EAS.SingularConvolutionContinuity

namespace EAS.SingularConvolutionTime

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- A spatially uniform stability estimate for the actual convolution. -/
theorem sub_bound {d : ℕ} {σ : ℝ} (ρ ν : OriginSpace d →ᵇ ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hν : Integrable ν) (x : OriginSpace d) :
    |EAS.SingularConvolution.convolution σ ρ x - EAS.SingularConvolution.convolution σ ν x| ≤
      ‖ρ - ν‖ * EAS.SingularConvolution.unitKernelMass d σ + ∫ y, |ρ y - ν y| := by
  have hiρ := EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ
    (fun y => ρ.norm_coe_le_norm y) x
  have hiν := EAS.SingularConvolution.integrable_kernel_density hσ hdim hν
    (fun y => ν.norm_coe_le_norm y) x
  have hD := EAS.SingularConvolution.norm_convolution_le hσ hdim (hρ.sub hν)
    (fun y => (ρ - ν).norm_coe_le_norm y) x
  have heq : (fun y => ‖x - y‖ ^ (-σ) * (ρ y - ν y)) =
      fun y => ‖x - y‖ ^ (-σ) * ρ y - ‖x - y‖ ^ (-σ) * ν y := by
    funext y
    ring
  dsimp only [EAS.SingularConvolution.convolution, Pi.sub_apply] at hD ⊢
  rw [heq, integral_sub hiρ hiν] at hD
  exact hD

/-- Joint continuity along moving spatial points, from density convergence
in L1∩C_b and continuity of the actual singular convolution in space. -/
theorem tendsto_moving {d : ℕ} {α : Type*} {l : Filter α} {σ : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : α → (OriginSpace d →ᵇ ℝ)) (ρ₀ : OriginSpace d →ᵇ ℝ)
    (X : α → OriginSpace d) (x₀ : OriginSpace d)
    (hρ : ∀ a, Integrable (ρ a)) (hρ₀ : Integrable ρ₀)
    (hρlim : Tendsto ρ l (𝓝 ρ₀)) (hX : Tendsto X l (𝓝 x₀))
    (hL1 : Tendsto (fun a => ∫ y, |ρ a y - ρ₀ y|) l (𝓝 0)) :
    Tendsto (fun a => EAS.SingularConvolution.convolution σ (ρ a) (X a)) l
      (𝓝 (EAS.SingularConvolution.convolution σ ρ₀ x₀)) := by
  have hnorm : Tendsto (fun a => ‖ρ a - ρ₀‖) l (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hρlim
  have hfirst : Tendsto (fun a => EAS.SingularConvolution.convolution σ (ρ a) (X a) -
      EAS.SingularConvolution.convolution σ ρ₀ (X a)) l (𝓝 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall (fun a => by
      simpa only [Real.norm_eq_abs] using sub_bound (ρ a) ρ₀ hσ hdim (hρ a) hρ₀ (X a)))
    simpa only [zero_mul, zero_add] using
      (hnorm.mul_const (EAS.SingularConvolution.unitKernelMass d σ)).add hL1
  have hsp := (EAS.SingularConvolutionContinuity.continuous_convolution hσ hdim hρ₀
    (fun y => ρ₀.norm_coe_le_norm y)).continuousAt.tendsto.comp hX
  have hsecond := hsp.sub_const (EAS.SingularConvolution.convolution σ ρ₀ x₀)
  have htotal : Tendsto (fun a => EAS.SingularConvolution.convolution σ (ρ a) (X a) -
      EAS.SingularConvolution.convolution σ ρ₀ x₀) l (𝓝 0) := by
    convert hfirst.add hsecond using 1
    · funext a
      dsimp only [Function.comp_apply]
      ring
    · simp only [sub_self, zero_add]
  exact tendsto_sub_nhds_zero_iff.mp htotal


/-- Continuity of the singular damping coefficient along a continuous
trajectory, derived from the classical density topology. -/
theorem continuousOn_moving {d : ℕ} {σ T : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (X : ℝ → OriginSpace d)
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hX : ContinuousOn X (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0)) :
    ContinuousOn (fun s => EAS.SingularConvolution.convolution σ (ρ s) (X s)) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro s
  have hval : Tendsto (fun r : Icc (0 : ℝ) T => (r : ℝ)) (𝓝 s) (𝓝[Icc 0 T] (s : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Filter.Eventually.of_forall (fun r => r.property)⟩
  exact tendsto_moving hσ hdim (fun r : Icc (0 : ℝ) T => ρ r) (ρ s)
    (fun r : Icc (0 : ℝ) T => X r) (X s)
    (fun r => hρ r r.property) (hρ s s.property)
    hρc.domRestrict.continuousAt hX.domRestrict.continuousAt ((hL1 s s.property).comp hval)

end EAS.SingularConvolutionTime

#print axioms EAS.SingularConvolutionTime.tendsto_moving

#print axioms EAS.SingularConvolutionTime.continuousOn_moving
