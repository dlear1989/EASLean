import EAS.CoordinateDual
import EAS.RegularizedAlignmentFrechet
import EAS.AlignmentGradientContinuity
import EAS.AlignmentGradientBound
import EAS.AlignmentContinuity

namespace EAS.AlignmentFrechet

open MeasureTheory Set Metric Filter
open scoped NNReal Topology BigOperators

/-- The singular gradient as a genuine covector. -/
noncomputable def gradient {d : ℕ} (σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ) (x : OriginSpace d) :
    OriginSpace d →L[ℝ] ℝ :=
  EAS.CoordinateDual.ofCoefficients (fun i =>
    EAS.AlignmentDerivativeLimit.gradient i σ ρ v x (Dv x (EuclideanSpace.single i 1)))

@[simp] theorem gradient_apply_single {d : ℕ} (σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ) (x : OriginSpace d) (i : Fin (d + 1)) :
    gradient σ ρ v Dv x (EuclideanSpace.single i 1) =
      EAS.AlignmentDerivativeLimit.gradient i σ ρ v x (Dv x (EuclideanSpace.single i 1)) :=
  EAS.CoordinateDual.apply_single _ _

/-- Operator norm control implies all the coordinate derivative bounds. -/
theorem coordinate_bound {d : ℕ} {K : ℝ≥0}
    {Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ} (hK : ∀ x, ‖Dv x‖ ≤ (K : ℝ))
    (x : OriginSpace d) (i : Fin (d + 1)) :
    |Dv x (EuclideanSpace.single i 1)| ≤ (K : ℝ) := by
  simpa only [Real.norm_eq_abs, PiLp.norm_single, abs_one, mul_one] using
    ((Dv x).le_opNorm (EuclideanSpace.single i (1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _))

/-- Evaluation of the full regularized derivative recovers the already
verified scalar derivative integrand exactly. -/
theorem regularized_apply {d : ℕ} {ε σ : ℝ} (hε : 0 < ε)
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (x : OriginSpace d) (i : Fin (d + 1))
    (hi : Integrable (EAS.RegularizedAlignmentFrechet.integrand ε σ ρ v Dv x)) :
    (∫ y, EAS.RegularizedAlignmentFrechet.integrand ε σ ρ v Dv x y)
        (EuclideanSpace.single i 1) =
      ∫ y, EAS.RegularizedAlignment.derivativeIntegrand i ε σ ρ v x
        (Dv x (EuclideanSpace.single i 1)) y := by
  rw [ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [EAS.RegularizedAlignmentFrechet.integrand,
    EAS.RegularizedAlignment.derivativeIntegrand, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, EAS.RegularizedKernel.fderiv_apply hε, smul_eq_mul]
  ring

/-- Uniform power bounds also control convergence of operator-valued maps. -/
theorem uniformly_of_norm_power_bound {X F : Type*} [NormedAddCommGroup F]
    {f : ℝ → X → F} {g : X → F} {p D : ℝ} (hp : 0 < p)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ x, ‖f ε x - g x‖ ≤ D * ε ^ p) :
    TendstoUniformly f g (𝓝[>] (0 : ℝ)) := by
  have hc : Continuous (fun ε : ℝ => D * ε ^ p) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
  have hlim : Tendsto (fun ε : ℝ => D * ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hδ)] with ε hε he
  intro x
  rw [dist_comm, dist_eq_norm]
  exact (hb ε hε x).trans_lt he

/-- The full singular Frechet derivative is obtained by uniform convergence
of genuine regularized Frechet derivatives. No attainment of any extremum
and no continuity of density are required. -/
theorem hasFDerivAt {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (hvD : ∀ x, HasFDerivAt v (Dv x) x) (x : OriginSpace d) :
    HasFDerivAt (EAS.AlignmentIntegrability.alignment σ ρ v) (gradient σ ρ v Dv x) x := by
  obtain ⟨C, hC, hprofile⟩ := EAS.AlignmentCutoffs.profile_derivative_bound d
  have hK (z : OriginSpace d) : ‖Dv z‖ ≤ (K : ℝ) := (hvD z).le_of_lipschitz hv
  let Dε : ℝ → OriginSpace d → (OriginSpace d →L[ℝ] ℝ) := fun ε z =>
    ∫ y, EAS.RegularizedAlignmentFrechet.integrand ε σ ρ v Dv z y
  have hd {ε : ℝ} (hε : 0 < ε) (z : OriginSpace d) :=
    EAS.RegularizedAlignmentFrechet.derivative hε hσ hC.le hprofile ρ v Dv hρ hvD hU hK z
  have hp : 0 < (((d + 1 : ℕ) : ℝ) - σ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using sub_pos.mpr hdim
  let Q : ℝ := ∫ y in ball (0 : OriginSpace d) 2, ‖y‖ ^ (-σ)
  have hDlim : TendstoUniformly Dε (gradient σ ρ v Dv) (𝓝[>] (0 : ℝ)) := by
    apply uniformly_of_norm_power_bound (p := (((d + 1 : ℕ) : ℝ) - σ))
      (D := ((d + 1 : ℕ) : ℝ) * (((2 * C + σ + 1) * (K : ℝ) * M) * Q)) hp
    intro ε hε z
    calc
      _ ≤ ∑ i : Fin (d + 1), |(Dε ε z - gradient σ ρ v Dv z) (EuclideanSpace.single i 1)| :=
        EAS.CoordinateDual.norm_le_sum _
      _ ≤ ∑ _i : Fin (d + 1), ((2 * C + σ + 1) * (K : ℝ) * M) * ε ^ (((d + 1 : ℕ) : ℝ) - σ) * Q := by
        apply Finset.sum_le_sum
        intro i _
        rw [ContinuousLinearMap.sub_apply, gradient_apply_single]
        dsimp only [Dε]
        rw [regularized_apply hε ρ v Dv z i (hd hε z).1]
        exact EAS.AlignmentDerivativeLimit.derivative_error_bound i hσ hdim hε hC.le hprofile
          hρ hM hv z _ (coordinate_bound hK z i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hAlim : TendstoUniformly (fun ε z => EAS.RegularizedAlignment.alignment ε σ ρ v z)
      (EAS.AlignmentIntegrability.alignment σ ρ v) (𝓝[>] (0 : ℝ)) := by
    apply EAS.AlignmentGradient.uniformly_of_power_bound
      (p := (((d + 1 : ℕ) : ℝ) - σ)) (D := (2 * U * M) * Q) hp
    intro ε hε z
    have heq : EAS.RegularizedAlignment.alignment ε σ ρ v z =
        ∫ y, EAS.AlignmentCutoffs.cutoff ε (z - y) *
          (‖z - y‖ ^ (-σ) * (v y - v z) * ρ y) := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [EAS.RegularizedAlignment.integrand, EAS.RegularizedKernel.kernel]
      ring
    have h := EAS.AlignmentCutoffErrors.alignment_error hσ hdim hε hρ hM hv hU z
    rw [← heq] at h
    convert h using 1 <;> (try dsimp only [Q]) <;> ring
  apply hasFDerivAt_of_tendstoUniformlyOnFilter
    (f := fun ε z => EAS.RegularizedAlignment.alignment ε σ ρ v z)
    (hDlim.tendstoUniformlyOnFilter.mono_right le_top)
  · have hpos : ∀ᶠ p : ℝ × OriginSpace d in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x, 0 < p.1 :=
      (show ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).prod_inl _
    filter_upwards [hpos] with p hp
    exact (hd hp p.2).2
  · exact Eventually.of_forall (fun z => hAlim.tendsto_at z)

/-- Continuity of the full gradient follows from the coordinate formulas. -/
theorem continuous_gradient {d : ℕ} {σ M U : ℝ} {K : ℝ≥0}
    (ρ v : OriginSpace d → ℝ) (Dv : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (hρ : Integrable ρ)
    (hM : ∀ y, |ρ y| ≤ M) (hv : LipschitzWith K v) (hU : ∀ y, |v y| ≤ U)
    (hvD : ∀ x, HasFDerivAt v (Dv x) x) (hDc : Continuous Dv) :
    Continuous (gradient σ ρ v Dv) := by
  unfold gradient EAS.CoordinateDual.ofCoefficients
  apply continuous_finsetSum
  intro i _
  exact (EAS.AlignmentGradientContinuity.continuous i ρ v _ hσ hdim hρ hM hv hU
    (hDc.clm_apply continuous_const)
    (coordinate_bound (fun z => (hvD z).le_of_lipschitz hv) · i)).smul
      (continuous_const (y := (EuclideanSpace.proj i : OriginSpace d →L[ℝ] ℝ)))

end EAS.AlignmentFrechet

#print axioms EAS.AlignmentFrechet.hasFDerivAt
#print axioms EAS.AlignmentFrechet.continuous_gradient
