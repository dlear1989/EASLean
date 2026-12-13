import EAS.AlignmentDerivativeLimit

namespace EAS.AlignmentGradient

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

/-- A common power error estimate gives uniform convergence as ε ↓ 0. -/
theorem uniformly_of_power_bound {X : Type*} {F : ℝ → X → ℝ} {g : X → ℝ}
    {p D : ℝ} (hp : 0 < p)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ x, |F ε x - g x| ≤ D * ε ^ p) :
    TendstoUniformly F g (𝓝[>] (0 : ℝ)) := by
  have hc : Continuous (fun ε : ℝ => D * ε ^ p) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
  have hlim : Tendsto (fun ε : ℝ => D * ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hlim.eventually (gt_mem_nhds hδ)] with ε hε he
  intro x
  rw [Real.dist_eq, abs_sub_comm]
  exact (hb ε hε x).trans_lt he

/-- Unit-speed coordinate lines do not increase distances. -/
theorem axis_lipschitz {d : ℕ} (i : Fin (d + 1)) (x : OriginSpace d) :
    LipschitzWith 1 (EAS.RegularizedAlignment.axis i x) := by
  apply LipschitzWith.mk_one
  intro s t
  have heq : EAS.RegularizedAlignment.axis i x s - EAS.RegularizedAlignment.axis i x t =
      (s - t) • EuclideanSpace.single i (1 : ℝ) := by
    dsimp only [EAS.RegularizedAlignment.axis]
    module
  rw [dist_eq_norm, heq, norm_smul]
  simp [Real.dist_eq]

/-- The spatial derivative formula for the singular alignment component.
The regularized derivatives converge uniformly; no dominated derivative
interchange is made at the moving singularity. Density may be signed. -/
theorem derivative_along_axis {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (i : Fin (d + 1)) {ρ v : OriginSpace d → ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (hρ : Integrable ρ) (hM : ∀ y, |ρ y| ≤ M)
    (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (x : OriginSpace d) (dv : ℝ → ℝ)
    (hvD : ∀ s, HasDerivAt (fun r => v (EAS.RegularizedAlignment.axis i x r)) (dv s) s)
    (t : ℝ) :
    HasDerivAt (fun s => EAS.AlignmentIntegrability.alignment σ ρ v
      (EAS.RegularizedAlignment.axis i x s))
      (EAS.AlignmentDerivativeLimit.gradient i σ ρ v
        (EAS.RegularizedAlignment.axis i x t) (dv t)) t := by
  obtain ⟨C, hCpos, hC⟩ := EAS.AlignmentCutoffs.profile_derivative_bound d
  have hLip : LipschitzWith K (fun s => v (EAS.RegularizedAlignment.axis i x s)) := by
    simpa only [mul_one, Function.comp_def] using hv.comp (axis_lipschitz i x)
  have hDv (s : ℝ) : |dv s| ≤ (K : ℝ) := by
    simpa only [Real.norm_eq_abs] using (hvD s).le_of_lipschitz hLip
  have hp : 0 < (((d + 1 : ℕ) : ℝ) - σ) := by
    apply sub_pos.mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hdim
  let J : ℝ := ∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)
  have hA : TendstoUniformly
      (fun ε s => EAS.RegularizedAlignment.alignment ε σ ρ v (EAS.RegularizedAlignment.axis i x s))
      (fun s => EAS.AlignmentIntegrability.alignment σ ρ v (EAS.RegularizedAlignment.axis i x s))
      (𝓝[>] (0 : ℝ)) := by
    apply uniformly_of_power_bound (p := (((d + 1 : ℕ) : ℝ) - σ))
      (D := (2 * U * M) * J) hp
    intro ε hε s
    have h := EAS.AlignmentCutoffErrors.alignment_error hσ hdim hε hρ hM hv hU
      (EAS.RegularizedAlignment.axis i x s)
    have heq : EAS.RegularizedAlignment.alignment ε σ ρ v (EAS.RegularizedAlignment.axis i x s) =
        ∫ y, EAS.AlignmentCutoffs.cutoff ε (EAS.RegularizedAlignment.axis i x s - y) *
          (‖EAS.RegularizedAlignment.axis i x s - y‖ ^ (-σ) *
            (v y - v (EAS.RegularizedAlignment.axis i x s)) * ρ y) := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [EAS.RegularizedAlignment.integrand, EAS.RegularizedKernel.kernel]
      ring
    rw [← heq] at h
    convert h using 1
    dsimp only [J]
    ring
  have hG : TendstoUniformly
      (fun ε s => ∫ y, EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v
        (EAS.RegularizedAlignment.axis i x s) (dv s) y)
      (fun s => EAS.AlignmentDerivativeLimit.gradient i σ ρ v
        (EAS.RegularizedAlignment.axis i x s) (dv s)) (𝓝[>] (0 : ℝ)) := by
    apply uniformly_of_power_bound (p := (((d + 1 : ℕ) : ℝ) - σ))
      (D := ((2 * C + σ + 1) * (K : ℝ) * M) * J) hp
    intro ε hε s
    have h := EAS.AlignmentDerivativeLimit.derivative_error_bound i hσ hdim hε
      hCpos.le hC hρ hM hv (EAS.RegularizedAlignment.axis i x s) (dv s) (hDv s)
    convert h using 1
    dsimp only [J]
    ring
  refine hasDerivAt_of_tendstoUniformly
    (f := fun ε s => EAS.RegularizedAlignment.alignment ε σ ρ v (EAS.RegularizedAlignment.axis i x s))
    hG ?_ (fun s => hA.tendsto_at s) t
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  intro s
  exact (EAS.RegularizedAlignment.derivative_along_axis i hε hσ hCpos.le K.coe_nonneg
    hC ρ v hρ hv.continuous hU x dv hvD hDv s).2

end EAS.AlignmentGradient

#print axioms EAS.AlignmentGradient.derivative_along_axis
