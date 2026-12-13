import EAS.TruncatedInfimum
import EAS.SingularConvolutionTime
import EAS.AlignmentContinuity

namespace EAS.GlobalAlignmentSign

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The nonlocal alignment generator preserves nonnegativity on the
whole space. The infimum is truncated at zero and need not be attained. -/
theorem nonneg {d : ℕ} {σ T M C : ℝ}
    (q ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (X : ℝ → OriginSpace d → OriginSpace d)
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hC : 0 ≤ C)
    (hqc : ContinuousOn q (Icc 0 T)) (hρc : ContinuousOn ρ (Icc 0 T))
    (hρi : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 T, ∀ y, |ρ s y| ≤ M)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ ρ s y)
    (hL1 : ∀ s ∈ Icc 0 T, Filter.Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hMass : ∀ s ∈ Icc 0 T, ∀ x, EAS.SingularConvolution.convolution σ (ρ s) x ≤ C)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (honto : ∀ s ∈ Icc 0 T, Function.Surjective (X s))
    (hinit : ∀ x, 0 ≤ q 0 x)
    (hd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => q r (X r a))
      (EAS.AlignmentIntegrability.alignment σ (ρ s) (q s) (X s a)) s) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ q t x := by
  let b := fun a s => EAS.SingularConvolution.convolution σ (ρ s) (X s a)
  let dz := fun a s => EAS.AlignmentIntegrability.alignment σ (ρ s) (q s) (X s a)
  apply EAS.TruncatedInfimum.nonneg q X dz b hT hC hqc honto (fun a => hinit (X 0 a))
  · intro a
    have he : Continuous (fun p : (OriginSpace d →ᵇ ℝ) × OriginSpace d => p.1 p.2) := continuous_eval
    exact he.comp_continuousOn (hqc.prodMk (hXc a))
  · intro a
    exact EAS.SingularConvolutionTime.continuousOn_moving hσ hdim ρ _ hρi hρc (hXc a) hL1
  · intro a s hs
    exact integral_nonneg (fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hρpos s hs y))
  · exact hd
  · intro a s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    let x := X s a
    let w : OriginSpace d → ℝ := fun y => ‖x - y‖ ^ (-σ) * ρ s y
    have hw : Integrable w := EAS.SingularConvolution.integrable_kernel_density hσ hdim (hρi s hs') (hM s hs') x
    have hwq : Integrable (fun y => w y * q s y) := hw.mul_bdd (q s).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (q s).norm_coe_le_norm y))
    have heq : dz a s + b a s * q s x = ∫ y, w y * q s y := by
      have hf : (fun y => ‖x - y‖ ^ (-σ) * (q s y - q s x) * ρ s y) =
          fun y => w y * q s y - q s x * w y := by funext y; dsimp only [w]; ring
      dsimp only [dz, EAS.AlignmentIntegrability.alignment]
      change (∫ y, ‖x - y‖ ^ (-σ) * (q s y - q s x) * ρ s y) + b a s * q s x = _
      rw [hf, integral_sub hwq (hw.const_mul _), integral_const_mul]
      change (∫ y, w y * q s y) - q s x * (∫ y, w y) + (∫ y, w y) * q s x = _
      ring
    rw [heq]
    apply EAS.halfspace_source_lower (min_le_left _ _) hw hwq
      (Filter.Eventually.of_forall (fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hρpos s hs' y))) _
      (hMass s hs' x)
    have hbounded : BddBelow (range (q s)) := by
      simpa only [image_univ] using ((q s).isBounded_image univ).bddBelow
    exact Filter.Eventually.of_forall (fun y => (min_le_right _ _).trans (csInf_le hbounded ⟨y, rfl⟩))

end EAS.GlobalAlignmentSign

#print axioms EAS.GlobalAlignmentSign.nonneg
