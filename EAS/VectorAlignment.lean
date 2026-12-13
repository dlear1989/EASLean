import EAS.AlignmentVectorCbOne
import EAS.ClassicalVelocityCharacteristics

namespace EAS.VectorAlignment

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual vector integral is absolutely integrable for bounded
velocity and integrable bounded density throughout the full range. -/
theorem integrable {d : ℕ} {σ M : ℝ} (ρ : OriginSpace d → ℝ)
    (u : OriginSpace d →ᵇ OriginSpace d) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    Integrable (fun y => (‖x - y‖ ^ (-σ) * ρ y) • (u y - u x)) := by
  exact (EAS.SingularConvolution.integrable_kernel_density hσ hdim hρ hM x).smul_bdd
    (2 * ‖u‖) (u.continuous.sub continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => (norm_sub_le _ _).trans
      (by linarith [u.norm_coe_le_norm y, u.norm_coe_le_norm x])))

/-- Finite coordinate assembly agrees with the genuine Bochner integral. -/
theorem integral_eq {d : ℕ} {σ M : ℝ} (ρ : OriginSpace d → ℝ)
    (u : OriginSpace d →ᵇ OriginSpace d) (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    EAS.AlignmentVectorCbOne.alignment σ ρ u x =
      ∫ y, (‖x - y‖ ^ (-σ) * ρ y) • (u y - u x) := by
  ext j
  rw [EAS.AlignmentVectorCbOne.alignment_apply]
  have he := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (integrable ρ u hσ hdim hρ hM x)
  change _ = (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ y, (‖x - y‖ ^ (-σ) * ρ y) • (u y - u x))
  rw [← he]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_smul, map_sub, PiLp.proj_apply, smul_eq_mul]
  ring

/-- Every constant linear projection satisfies the same scalar alignment
equation, permitting a norm maximum principle without choosing a maximizer. -/
theorem projection {d : ℕ} {σ M : ℝ} (ρ : OriginSpace d → ℝ)
    (u : OriginSpace d →ᵇ OriginSpace d) (ℓ : OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M) (x : OriginSpace d) :
    ℓ (EAS.AlignmentVectorCbOne.alignment σ ρ u x) =
      EAS.AlignmentIntegrability.alignment σ ρ (fun y => ℓ (u y)) x := by
  rw [integral_eq ρ u hσ hdim hρ hM x, ← ℓ.integral_comp_comm (integrable ρ u hσ hdim hρ hM x)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_smul, map_sub, smul_eq_mul]
  ring

/-- The full vector velocity ODE follows from its genuine scalar PDE
components along each classical characteristic. -/
theorem along_characteristic {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (γ : ℝ → OriginSpace d) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (hγ : HasDerivAt γ (EAS.ClassicalDensityCharacteristics.velocity sol s (γ s)) s) :
    HasDerivAt (fun t => EAS.ClassicalDensityCharacteristics.velocity sol t (γ t))
      (EAS.AlignmentVectorCbOne.alignment σ (EAS.ClassicalDensityCharacteristics.density sol s)
        (EAS.ClassicalDensityCharacteristics.velocity sol s) (γ s)) s := by
  change HasFDerivAt _ ((ContinuousLinearMap.id ℝ ℝ).smulRight _) s
  rw [← hasFDerivWithinAt_univ]
  apply (hasFDerivWithinAt_piLp 2).mpr
  intro j
  have h := EAS.ClassicalVelocityCharacteristics.velocity_along_characteristic sol hσ hdim j γ hs hγ
  convert h.hasFDerivAt.hasFDerivWithinAt using 1
  ext r
  simp [EAS.AlignmentVectorCbOne.alignment_apply]
  rfl

end EAS.VectorAlignment

#print axioms EAS.VectorAlignment.projection
#print axioms EAS.VectorAlignment.along_characteristic
