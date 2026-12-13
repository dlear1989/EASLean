import EAS.GlobalAlignmentSign
import EAS.VectorAlignment

namespace EAS.VelocityMaximum

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction RealInnerProductSpace

/-- The inviscid velocity maximum principle on an onto characteristic flow.
Linear projections and the truncated infimum avoid spatial maximizers. -/
theorem norm_le_initial {d : ℕ} {σ T M C : ℝ}
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d)) (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (X : ℝ → OriginSpace d → OriginSpace d)
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hC : 0 ≤ C)
    (huc : ContinuousOn u (Icc 0 T)) (hρc : ContinuousOn ρ (Icc 0 T))
    (hρi : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 T, ∀ y, |ρ s y| ≤ M)
    (hρpos : ∀ s ∈ Icc 0 T, ∀ y, 0 ≤ ρ s y)
    (hL1 : ∀ s ∈ Icc 0 T, Filter.Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (hMass : ∀ s ∈ Icc 0 T, ∀ x, EAS.SingularConvolution.convolution σ (ρ s) x ≤ C)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (honto : ∀ s ∈ Icc 0 T, Function.Surjective (X s))
    (hd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => u r (X r a))
      (EAS.AlignmentVectorCbOne.alignment σ (ρ s) (u s) (X s a)) s) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖u 0‖ := by
  have hproj (ℓ : OriginSpace d →L[ℝ] ℝ) :
      ∀ t ∈ Icc 0 T, ∀ x, ℓ (u t x) ≤ ‖ℓ‖ * ‖u 0‖ := by
    let B : ℝ := ‖ℓ‖ * ‖u 0‖
    let q : ℝ → (OriginSpace d →ᵇ ℝ) := fun s =>
      BoundedContinuousFunction.const (OriginSpace d) B - ℓ.compLeftContinuousBounded _ (u s)
    have hqc : ContinuousOn q (Icc 0 T) :=
      continuousOn_const.sub ((ℓ.compLeftContinuousBounded _).continuous.comp_continuousOn huc)
    have hinit (x : OriginSpace d) : 0 ≤ q 0 x := by
      change 0 ≤ B - ℓ (u 0 x)
      exact sub_nonneg.mpr ((le_abs_self _).trans (((ℓ.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left ((u 0).norm_coe_le_norm x) (norm_nonneg ℓ))))
    have hqD (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :
        HasDerivAt (fun r => q r (X r a))
          (EAS.AlignmentIntegrability.alignment σ (ρ s) (q s) (X s a)) s := by
      have hp := ℓ.hasFDerivAt.comp_hasDerivAt s (hd a s hs)
      rw [EAS.VectorAlignment.projection (ρ s) (u s) ℓ hσ hdim
        (hρi s ⟨hs.1.le, hs.2.le⟩) (hM s ⟨hs.1.le, hs.2.le⟩)] at hp
      have heq : EAS.AlignmentIntegrability.alignment σ (ρ s) (q s) (X s a) =
          -EAS.AlignmentIntegrability.alignment σ (ρ s) (fun y => ℓ (u s y)) (X s a) := by
        simp only [EAS.AlignmentIntegrability.alignment]
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with y
        change ‖X s a - y‖ ^ (-σ) * ((B - ℓ (u s y)) - (B - ℓ (u s (X s a)))) * ρ s y = _
        ring
      rw [heq]
      exact hp.const_sub B
    have hn := EAS.GlobalAlignmentSign.nonneg q ρ X hT hσ hdim hC hqc hρc hρi hM hρpos hL1 hMass hXc honto hinit hqD
    intro t ht x
    exact sub_nonneg.mp (hn t ht x)
  intro t ht
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro x
  have h := hproj (innerSL ℝ (u t x)) t ht x
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, innerSL_apply_norm] at h
  by_cases hz : ‖u t x‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hp : 0 < ‖u t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    rw [pow_two] at h
    exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm] using h)

end EAS.VelocityMaximum

#print axioms EAS.VelocityMaximum.norm_le_initial
