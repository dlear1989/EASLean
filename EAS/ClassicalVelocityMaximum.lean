import EAS.VelocityMaximum
import EAS.ClassicalTransportFlow

namespace EAS.ClassicalVelocityMaximum

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The velocity norm cannot increase from any starting time in the
classical interval. Density nonnegativity and all characteristic inputs
are derived from the PDE and the initial density alone. -/
theorem norm_le_from {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ∀ t ∈ Icc τ T, ‖EAS.ClassicalDensityCharacteristics.velocity sol t‖ ≤
      ‖EAS.ClassicalDensityCharacteristics.velocity sol τ‖ := by
  obtain ⟨e, L, he0, hec, hed, heL, heInv⟩ := EAS.ClassicalTransportFlow.exists_flow sol
  let S := T - τ
  have hS : 0 ≤ S := sub_nonneg.mpr hτ.2
  let u := fun r => EAS.ClassicalDensityCharacteristics.velocity sol (τ + r)
  let ρ := fun r => EAS.ClassicalDensityCharacteristics.density sol (τ + r)
  let X := fun r a => e (τ + r) a
  have huc : Continuous u := (EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous).comp
    (continuous_const.add continuous_id)
  have hρc : Continuous ρ := (EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous).comp
    (continuous_const.add continuous_id)
  have hρi (r : ℝ) (_hr : r ∈ Icc 0 S) : Integrable (ρ r) :=
    sol.fields.density_integrable (projIcc 0 T hT (τ + r))
  have hL1 (r : ℝ) (_hr : r ∈ Icc 0 S) : Tendsto (fun z => ∫ y, |ρ z y - ρ r y|)
      (𝓝[Icc 0 S] r) (𝓝 0) := by
    have hp : Continuous (fun z : ℝ => projIcc 0 T hT (τ + z)) :=
      continuous_projIcc.comp (continuous_const.add continuous_id)
    exact ((sol.fields.density_L1_continuous (projIcc 0 T hT (τ+r))).comp hp.continuousAt).mono_left nhdsWithin_le_nhds
  obtain ⟨M, hM⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound ρ (hρc.continuousOn (s := Icc 0 S))
  have hmass := EAS.DensityMassContinuity.continuousOn_mass (fun r => ρ r) hρi hL1
  obtain ⟨N, hN⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound _ hmass
  let C := (M : ℝ) * EAS.SingularConvolution.unitKernelMass d σ + (N : ℝ)
  have hC : 0 ≤ C := by
    apply add_nonneg _ N.coe_nonneg
    apply mul_nonneg M.coe_nonneg
    exact integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hmap (r : ℝ) (hr : r ∈ Icc 0 S) : τ + r ∈ Icc 0 T :=
    ⟨add_nonneg hτ.1 hr.1, by dsimp only [S] at hr; linarith [hr.2]⟩
  have hρpos := EAS.ClassicalFlow.density_nonneg sol hρinit
  have hXc (a : OriginSpace d) : ContinuousOn (fun r => X r a) (Icc 0 S) := by
    exact (hec.comp ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn
  have hd (a : OriginSpace d) (r : ℝ) (hr : r ∈ Ioo 0 S) :
      HasDerivAt (fun z => u z (X z a))
        (EAS.AlignmentVectorCbOne.alignment σ (ρ r) (u r) (X r a)) r := by
    have hs : τ + r ∈ Ioo 0 T := ⟨by linarith [hτ.1, hr.1], by dsimp only [S] at hr; linarith [hr.2]⟩
    have hv := EAS.VectorAlignment.along_characteristic sol hσ hdim (fun s => e s a) hs (hed a _ hs)
    have hf := hv.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).const_add τ)
    simpa [u, ρ, X, Function.comp_def] using hf
  have h := EAS.VelocityMaximum.norm_le_initial u ρ X hS hσ hdim hC huc.continuousOn hρc.continuousOn
    hρi (fun r hr y => ((ρ r).norm_coe_le_norm y).trans (hM r hr))
    (fun r hr y => hρpos _ (hmap r hr) y) hL1
    (fun r hr x => (le_abs_self _).trans ((EAS.SingularConvolution.norm_convolution_le hσ hdim
      (hρi r hr) (fun y => ((ρ r).norm_coe_le_norm y).trans (hM r hr)) x).trans
        (add_le_add (le_refl _) ((le_abs_self _).trans (hN r hr)))))
    hXc (fun r _ => (e (τ+r)).surjective) hd
  intro t ht
  have hr : t - τ ∈ Icc 0 S := ⟨sub_nonneg.mpr ht.1, by dsimp only [S]; linarith [ht.2]⟩
  simpa only [u, add_sub_cancel, add_zero] using h (t-τ) hr

/-- The actual uniform velocity norm is nonincreasing on [0,T]. -/
theorem antitoneOn {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x) :
    AntitoneOn (fun t => ‖EAS.ClassicalDensityCharacteristics.velocity sol t‖) (Icc 0 T) := by
  intro s hs t ht hst
  exact norm_le_from sol hσ hdim hρinit hs t ⟨hst, ht.2⟩

/-- The article's initial-time bound in the actual compact-interval fields. -/
theorem initial_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (t : Icc (0 : ℝ) T) :
    ‖sol.fields.velocity t‖ ≤ ‖sol.fields.velocity ⟨0, le_rfl, hT⟩‖ := by
  have h := norm_le_from sol hσ hdim hρinit ⟨le_rfl, hT⟩ t t.property
  simpa only [EAS.ClassicalDensityCharacteristics.velocity,
    EAS.ClassicalInterval.extend_of_mem hT _ t.property,
    EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using h

end EAS.ClassicalVelocityMaximum

#print axioms EAS.ClassicalVelocityMaximum.norm_le_from
#print axioms EAS.ClassicalVelocityMaximum.antitoneOn

#print axioms EAS.ClassicalVelocityMaximum.initial_bound
