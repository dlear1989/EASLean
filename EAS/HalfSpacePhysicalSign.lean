import EAS.HalfSpaceKernelIdentity
import EAS.SingularConvolutionTime

namespace EAS.HalfSpacePhysicalSign

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction

/-- Sign propagation from the actual alignment equation on trajectories.
The reflected PDE, singular-integral damping identity and uniform source
bounds are derived, rather than imposed as additional assumptions. -/
theorem outward_sign {d : ℕ} {σ T M N : ℝ} (j : Fin (d + 1))
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (u ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (X : ℝ → EAS.HalfSpaceKernelSource.Positive j → EAS.HalfSpaceKernelSource.Positive j)
    (hu : ContinuousOn u (Icc 0 T))
    (hρi : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 T, ∀ y, |ρ s y| ≤ M)
    (hN : ∀ s ∈ Icc 0 T, (∫ y, |ρ s y|) ≤ N)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ ρ s y)
    (heven : ∀ s ∈ Icc 0 T, ∀ y, ρ s (EAS.reflectCoord j y) = ρ s y)
    (hodd : ∀ s ∈ Icc 0 T, ∀ y, u s (EAS.reflectCoord j y) = -u s y)
    (hinit : ∀ x, 0 ≤ x j * u 0 x)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hz : ∀ a, ContinuousOn (fun s => u s (X s a).val) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (fun s => EAS.SingularConvolution.convolution σ (ρ s) (X s a).val) (Icc 0 T))
    (hd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => u r (X r a).val)
      (EAS.AlignmentIntegrability.alignment σ (ρ s) (u s) (X s a).val) s) :
    ∀ t ∈ Icc 0 T, ∀ x : OriginSpace d, 0 ≤ x j * u t x := by
  let C := M * EAS.SingularConvolution.unitKernelMass d σ + N
  have hM0 : 0 ≤ M := (abs_nonneg (ρ 0 0)).trans (hM 0 ⟨le_rfl, hT⟩ 0)
  have hN0 : 0 ≤ N := (integral_nonneg (fun _ => abs_nonneg _)).trans (hN 0 ⟨le_rfl, hT⟩)
  have hJ0 : 0 ≤ EAS.SingularConvolution.unitKernelMass d σ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hM0 hJ0) hN0
  let b := fun a s => EAS.SingularConvolution.convolution σ (ρ s) (X s a).val
  let dz := fun a s => EAS.AlignmentIntegrability.alignment σ (ρ s) (u s) (X s a).val
  have hD (a : EAS.HalfSpaceKernelSource.Positive j) (s : ℝ) (hs : s ∈ Icc 0 T) :=
    EAS.HalfSpaceKernelIdentity.damping_eq_convolution j (ρ s) (X s a)
      hσ hdim (hρi s hs) (hM s hs) (heven s hs)
  apply EAS.HalfSpaceKernelSource.outward_sign_of_kernel_equation
    (μ := EAS.HalfSpaceKernelSource.halfSpaceVolume j) j hσ hC u
    (fun s => ρ s) X dz b hu hodd hinit honto hz hbc hd
  · intro s hs
    exact ((ρ s).continuous.comp continuous_subtype_val).aestronglyMeasurable
  · intro s hs
    exact Filter.Eventually.of_forall (fun y => hρpos s hs y.val)
  · intro a s hs
    exact (hD a s hs).1
  · intro a s hs
    exact (hD a s hs).2.symm
  · intro a s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    exact (le_abs_self _).trans ((EAS.SingularConvolution.norm_convolution_le hσ hdim
      (hρi s hs') (hM s hs') (X s a).val).trans (add_le_add (le_refl _) (hN s hs')))
  · intro a s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    exact EAS.HalfSpaceKernelIdentity.alignment_eq_reflected j (ρ s) (u s) (X s a)
      hσ hdim (hρi s hs') (hM s hs') (heven s hs') (hodd s hs')


/-- The same physical sign theorem with all temporal continuity along
trajectories deduced from the actual classical norms and flow continuity. -/
theorem outward_sign_on_continuous_flow {d : ℕ} {σ T M N : ℝ} (j : Fin (d + 1))
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (u ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (X : ℝ → EAS.HalfSpaceKernelSource.Positive j → EAS.HalfSpaceKernelSource.Positive j)
    (hu : ContinuousOn u (Icc 0 T)) (hρc : ContinuousOn ρ (Icc 0 T))
    (hρi : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hL1 : ∀ s ∈ Icc 0 T, Filter.Tendsto (fun r => ∫ y, |ρ r y - ρ s y|)
      (𝓝[Icc 0 T] s) (𝓝 0))
    (hM : ∀ s ∈ Icc 0 T, ∀ y, |ρ s y| ≤ M)
    (hN : ∀ s ∈ Icc 0 T, (∫ y, |ρ s y|) ≤ N)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ ρ s y)
    (heven : ∀ s ∈ Icc 0 T, ∀ y, ρ s (EAS.reflectCoord j y) = ρ s y)
    (hodd : ∀ s ∈ Icc 0 T, ∀ y, u s (EAS.reflectCoord j y) = -u s y)
    (hinit : ∀ x, 0 ≤ x j * u 0 x)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hXc : ∀ a, ContinuousOn (fun s => (X s a).val) (Icc 0 T))
    (hd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => u r (X r a).val)
      (EAS.AlignmentIntegrability.alignment σ (ρ s) (u s) (X s a).val) s) :
    ∀ t ∈ Icc 0 T, ∀ x : OriginSpace d, 0 ≤ x j * u t x := by
  apply outward_sign j hT hσ hdim u ρ X hu hρi hM hN hρpos heven hodd hinit honto _ _ hd
  · intro a
    have he : Continuous (fun p : (OriginSpace d →ᵇ ℝ) × OriginSpace d => p.1 p.2) := continuous_eval
    exact he.comp_continuousOn (hu.prodMk (hXc a))
  · intro a
    exact EAS.SingularConvolutionTime.continuousOn_moving hσ hdim ρ
      (fun s => (X s a).val) hρi hρc (hXc a) hL1

end EAS.HalfSpacePhysicalSign

#print axioms EAS.HalfSpacePhysicalSign.outward_sign

#print axioms EAS.HalfSpacePhysicalSign.outward_sign_on_continuous_flow
