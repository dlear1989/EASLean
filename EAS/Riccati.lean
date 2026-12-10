import Mathlib

namespace EAS

open Set

/-- Scalar comparison on a compact interval of classical existence. -/
theorem riccati_time_bound {g dg : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn g (Icc 0 t))
    (hneg : ∀ s ∈ Icc 0 t, g s < 0)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (dg s) s)
    (hr : ∀ s ∈ Ioo 0 t, dg s ≤ -(g s)^2) :
    t ≤ 1 / (-g 0) - 1 / (-g t) ∧ t < 1 / (-g 0) := by
  let F : ℝ → ℝ := fun s => s - 1 / g s
  have hF : ContinuousOn F (Icc 0 t) :=
    continuousOn_id.sub (continuousOn_const.div hc (fun s hs => (hneg s hs).ne))
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt F (1 + dg s / (g s)^2) s := by
    have hn : g s ≠ 0 := (hneg s ⟨hs.1.le, hs.2.le⟩).ne
    have hraw :
        HasDerivAt F
          (1 - (0 * g s - 1 * dg s) / (g s)^2) s :=
      (hasDerivAt_id s).sub ((hasDerivAt_const s (1 : ℝ)).div (hd s hs) hn)
    simpa only [zero_mul, one_mul, zero_sub, neg_div, sub_neg_eq_add] using hraw
  have hmono : AntitoneOn F (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hF
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hder s hs).deriv]
      have hp := sq_pos_of_ne_zero ((hneg s ⟨hs.1.le, hs.2.le⟩).ne)
      have hq : dg s / (g s)^2 ≤ -1 := (div_le_iff₀ hp).2 (by linarith [hr s hs])
      linarith
  have htmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hcomp := hmono (show 0 ∈ Icc 0 t from ⟨le_rfl, ht⟩) htmem ht
  change t - 1 / g t ≤ 0 - 1 / g 0 at hcomp
  have hp : 0 < 1 / (-g t) := one_div_pos.mpr (neg_pos.mpr (hneg t htmem))
  simp only [div_neg] at hp ⊢
  constructor <;> linarith
/-- Scalar lifespan bound from the differential inequality at the origin. -/
theorem origin_time_bound {g dg a b : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t))
    (ha : ContinuousOn a (Icc 0 t))
    (hzero : g 0 < 0)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (dg s) s)
    (hineq : ∀ s ∈ Ioo 0 t, dg s + a s * g s ≤ 0)
    (hab : ∀ s ∈ Ioo 0 t, a s = g s - b s)
    (hb : ∀ s ∈ Ioo 0 t, 0 ≤ b s) :
    t ≤ 1 / (-g 0) - 1 / (-g t) ∧ t < 1 / (-g 0) := by
  -- Extend a continuously by its endpoint values.
  let p : ℝ → ℝ := fun x => max 0 (min x t)
  have hp : Continuous p :=
    continuous_const.max (continuous_id.min continuous_const)
  have hmem (x : ℝ) : p x ∈ Icc 0 t :=
    ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
  have hext : Continuous (fun x => a (p x)) := by
    apply continuousOn_univ.mp
    exact ha.comp hp.continuousOn (fun x _ => hmem x)

  -- A is a primitive of a on the comparison interval.
  let A : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, a (p x)
  have hA (s : ℝ) : HasDerivAt A (a (p s)) s := by
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      (hext.intervalIntegrable 0 s)
      (hext.stronglyMeasurableAtFilter _ _)
      hext.continuousAt).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr
    (fun s => (hA s).continuousAt)

  -- The integrating factor makes the product nonincreasing.
  let Q : ℝ → ℝ := fun s => Real.exp (A s) * g s
  have hQc : ContinuousOn Q (Icc 0 t) :=
    (Real.continuous_exp.comp hAc).continuousOn.mul hg
  have hQd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt Q
        ((Real.exp (A s) * a s) * g s + Real.exp (A s) * dg s) s := by
    have hps : p s = s := by
      simp only [p, min_eq_left hs.2.le, max_eq_right hs.1.le]
    have hAs : HasDerivAt A (a s) s := by
      simpa only [hps] using hA s
    exact hAs.exp.mul (hd s hs)
  have hmono : AntitoneOn Q (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hQc
    · intro s hs
      rw [interior_Icc] at hs
      exact (hQd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hQd s hs).deriv]
      calc
        (Real.exp (A s) * a s) * g s + Real.exp (A s) * dg s =
            Real.exp (A s) * (dg s + a s * g s) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (Real.exp_pos _).le (hineq s hs)

  -- Negativity holds also at the endpoints.
  have hneg (s : ℝ) (hs : s ∈ Icc 0 t) : g s < 0 := by
    have hQ0 : Q 0 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hzero
    have hQs : Q s < 0 :=
      lt_of_le_of_lt (hmono ⟨le_rfl, ht⟩ hs hs.1) hQ0
    by_contra! hnonneg
    exact (not_lt_of_ge (mul_nonneg (Real.exp_pos (A s)).le hnonneg)) hQs

  apply riccati_time_bound ht hg hneg hd
  intro s hs
  have h := hineq s hs
  rw [hab s hs] at h
  have hbg : b s * g s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hb s hs) (hneg s ⟨hs.1.le, hs.2.le⟩).le
  nlinarith [h, hbg]

/-- The longitudinal contribution cancels when the two origin identities
are added. -/
theorem origin_cancellation
    {a b L R : ℝ → ℝ} {σ s : ℝ}
    (ha : HasDerivAt a (-(a s)^2 - b s * a s + σ * L s) s)
    (hb : HasDerivAt b (-σ * (L s + R s)) s) :
    HasDerivAt (fun r => a r + b r)
      (-a s * (a s + b s) - σ * R s) s := by
  have hsum := ha.add hb
  have hid :
      (-(a s)^2 - b s * a s + σ * L s) + (-σ * (L s + R s)) =
        -a s * (a s + b s) - σ * R s := by
    ring
  rw [hid] at hsum
  exact hsum

/-- Lifespan comparison from the two origin identities and
nonnegativity of the transverse contribution. -/
theorem time_bound_of_origin_identities
    {a b L R : ℝ → ℝ} {σ t : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc 0 t))
    (hb : ContinuousOn b (Icc 0 t))
    (hzero : a 0 + b 0 < 0)
    (hda : ∀ s ∈ Ioo 0 t,
      HasDerivAt a (-(a s)^2 - b s * a s + σ * L s) s)
    (hdb : ∀ s ∈ Ioo 0 t,
      HasDerivAt b (-σ * (L s + R s)) s)
    (hb_nonneg : ∀ s ∈ Ioo 0 t, 0 ≤ b s)
    (hR : ∀ s ∈ Ioo 0 t, 0 ≤ R s) :
    t ≤ 1 / (-(a 0 + b 0)) - 1 / (-(a t + b t)) ∧
      t < 1 / (-(a 0 + b 0)) := by
  apply origin_time_bound
    (g := fun s => a s + b s)
    (dg := fun s => -a s * (a s + b s) - σ * R s)
    (a := a) (b := b) ht (ha.add hb) ha hzero
  · intro s hs
    exact origin_cancellation (hda s hs) (hdb s hs)
  · intro s hs
    change (-a s * (a s + b s) - σ * R s) + a s * (a s + b s) ≤ 0
    nlinarith only [mul_nonneg hσ (hR s hs)]
  · intro s _
    change a s = (a s + b s) - b s
    ring
  · exact hb_nonneg

/-- Transverse contribution to the identity at the origin, at a fixed time. -/
noncomputable def transverseContribution {d : ℕ} (σ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) →
         EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ j : Fin d, ∫ y : EuclideanSpace ℝ (Fin (d + 1)),
    (y j.succ * (u y) j.succ) * ρ y / (‖y‖ ^ (σ + 2))

/-- Outward transverse velocities and nonnegative density give R ≥ 0. -/
theorem transverseContribution_nonneg {d : ℕ} {σ : ℝ}
    {ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) →
         EuclideanSpace ℝ (Fin (d + 1))}
    (hρ : ∀ y, 0 ≤ ρ y)
    (hout : ∀ (y : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d),
      0 ≤ y j.succ * (u y) j.succ) :
    0 ≤ transverseContribution σ ρ u := by
  unfold transverseContribution
  apply Finset.sum_nonneg
  intro j _
  apply MeasureTheory.integral_nonneg
  intro y
  exact div_nonneg
    (mul_nonneg (hout y j) (hρ y))
    (Real.rpow_nonneg (norm_nonneg y) _)

end EAS
