/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/ReviewMomentumWitness.lean. -/
import TailMomentum
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory Filter Bornology
open scoped Topology

namespace EAS.Momentum

/-- A smooth, compactly supported, nonnegative density and velocity pair in every
positive dimension with nonzero vector total momentum. -/
theorem exists_smooth_compact_nonzero_momentum (n : ℕ) [NeZero n] :
    ∃ (ρ : EAS.HomogeneousInterpolation.Point n → ℝ)
      (u : EAS.HomogeneousInterpolation.Point n → EAS.HomogeneousInterpolation.Point n),
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      HasCompactSupport ρ ∧ HasCompactSupport u ∧
      0 ≤ ρ ∧ (∫ y, ρ y • u y) ≠ 0 := by
  let ρb : ContDiffBump (0 : EAS.HomogeneousInterpolation.Point n) :=
    ⟨1, 2, by norm_num, by norm_num⟩
  let ub : ContDiffBump (0 : EAS.HomogeneousInterpolation.Point n) :=
    ⟨3, 4, by norm_num, by norm_num⟩
  let e : EAS.HomogeneousInterpolation.Point n :=
    EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let ρ : EAS.HomogeneousInterpolation.Point n → ℝ := fun x => ρb x
  let u : EAS.HomogeneousInterpolation.Point n → EAS.HomogeneousInterpolation.Point n :=
    fun x => ub x • e
  have hρsmooth : ContDiff ℝ (⊤ : ℕ∞) ρ := ρb.contDiff
  have husmooth : ContDiff ℝ (⊤ : ℕ∞) u := ub.contDiff.smul contDiff_const
  have hρcomp : HasCompactSupport ρ := ρb.hasCompactSupport
  have hucomp : HasCompactSupport u := ub.hasCompactSupport.smul_right (f' := fun _ => e)
  have hρnonneg : 0 ≤ ρ := fun x => ρb.nonneg
  have he_ne : e ≠ 0 := by
    intro hzero
    have hcoord : e (0 : Fin n) = (0 : EAS.HomogeneousInterpolation.Point n) (0 : Fin n) := by
      rw [hzero]
    have hval : e (0 : Fin n) = (1 : ℝ) := by
      simp [e, EuclideanSpace.single]
    have hval0 : (0 : EAS.HomogeneousInterpolation.Point n) (0 : Fin n) = (0 : ℝ) := rfl
    rw [hval, hval0] at hcoord
    norm_num at hcoord
  have hpoint (y : EAS.HomogeneousInterpolation.Point n) : ρ y • u y = ρ y • e := by
    by_cases hρ0 : ρ y = 0
    · simp [ρ, u, hρ0]
    · have hmem : y ∈ Function.support ρb := by simpa [ρ] using hρ0
      rw [ρb.support_eq] at hmem
      have hyball : y ∈ Metric.ball (0 : EAS.HomogeneousInterpolation.Point n) 2 := by
        simpa [ρb] using hmem
      have hdist : dist y (0 : EAS.HomogeneousInterpolation.Point n) < 2 := by
        simpa only [Metric.mem_ball] using hyball
      have hmem : y ∈ Metric.closedBall (0 : EAS.HomogeneousInterpolation.Point n) ub.rIn := by
        rw [Metric.mem_closedBall]
        simpa [ub] using le_of_lt (lt_trans hdist (by norm_num : (2 : ℝ) < 3))
      have hub : ub y = 1 := ub.one_of_mem_closedBall hmem
      simp [ρ, u, hub]
  have hmom : (∫ y, ρ y • u y) = (∫ y, ρ y) • e := by
    rw [integral_congr_ae (Eventually.of_forall hpoint)]
    exact integral_smul_const (μ := volume) _ _
  have hintpos : 0 < ∫ y, ρ y := by
    simpa [ρ] using (ρb.integral_pos (μ := volume))
  refine ⟨ρ, u, hρsmooth, husmooth, hρcomp, hucomp, hρnonneg, ?_⟩
  rw [hmom]
  exact smul_ne_zero (ne_of_gt hintpos) he_ne

/-- If the total momentum is nonzero, the vector scaled limit gives a two-sided
order-|x|^(-σ) bound on the alignment term at infinity. -/
theorem alignment_order_of_nonzero_momentum {n : ℕ} {σ : ℝ} (hs : 0 < σ)
    {ρ : EAS.HomogeneousInterpolation.Point n → ℝ}
    {u : EAS.HomogeneousInterpolation.Point n → EAS.HomogeneousInterpolation.Point n}
    (hr : Continuous ρ) (hu : Continuous u) (hp : HasCompactSupport u)
    (hne : (∫ y, ρ y • u y) ≠ 0) :
    (∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
      (‖∫ y, ρ y • u y‖ / 2) * ‖x‖ ^ (-σ) ≤
        ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖) ∧
    (∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
      ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ ≤
        (3 * ‖∫ y, ρ y • u y‖ / 2) * ‖x‖ ^ (-σ)) := by
  let P : EAS.HomogeneousInterpolation.Point n := ∫ y, ρ y • u y
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hne
  have h := (EAS.HomogeneousInterpolation.alignment_momentum_limit (n := n) (σ := σ)
    hs hr hu hp).norm
  have hlow : ∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
      ‖P‖ / 2 < ‖‖x‖ ^ σ • EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ :=
    h.eventually (lt_mem_nhds (half_lt_self hpos))
  have hhigh : ∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
      ‖‖x‖ ^ σ • EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ <
        3 * ‖P‖ / 2 :=
    h.eventually (gt_mem_nhds (by linarith : ‖P‖ < 3 * ‖P‖ / 2))
  have hnormevent :
      ∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
        (1 : ℝ) ≤ ‖x‖ := by
    simpa using eventually_cobounded_le_norm (E := EAS.HomogeneousInterpolation.Point n) 1
  constructor
  · filter_upwards [hlow, hnormevent] with x hx hx1
    have hp0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
    have hxp : 0 < ‖x‖ ^ σ := Real.rpow_pos_of_pos hp0 σ
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hp0.le σ)] at hx
    have hle : ‖P‖ / 2 / ‖x‖ ^ σ ≤
        ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ :=
      (div_le_iff₀ hxp).mpr (by linarith)
    have hrewrite : ‖P‖ / 2 / ‖x‖ ^ σ =
        (‖P‖ / 2) * ‖x‖ ^ (-σ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le]
    rwa [hrewrite] at hle
  · filter_upwards [hhigh, hnormevent] with x hx hx1
    have hp0 : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
    have hxp : 0 < ‖x‖ ^ σ := Real.rpow_pos_of_pos hp0 σ
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hp0.le σ)] at hx
    have hle : ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ ≤
        3 * ‖P‖ / 2 / ‖x‖ ^ σ :=
      (le_div_iff₀ hxp).mpr (by linarith)
    have hrewrite : 3 * ‖P‖ / 2 / ‖x‖ ^ σ =
        (3 * ‖P‖ / 2) * ‖x‖ ^ (-σ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le]
    rwa [hrewrite] at hle

/-- Existential reading of "can have": there are smooth, compactly supported,
nonnegative initial data with nonzero total momentum whose alignment term has
a genuine order-`|x|^(-σ)` two-sided tail at infinity. -/
theorem exists_smooth_compact_alignment_tail (n : ℕ) [NeZero n] {σ : ℝ} (hs : 0 < σ) :
    ∃ (ρ : EAS.HomogeneousInterpolation.Point n → ℝ)
      (u : EAS.HomogeneousInterpolation.Point n → EAS.HomogeneousInterpolation.Point n),
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      HasCompactSupport ρ ∧ HasCompactSupport u ∧ 0 ≤ ρ ∧
      (∫ y, ρ y • u y) ≠ 0 ∧
      (∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
        (‖∫ y, ρ y • u y‖ / 2) * ‖x‖ ^ (-σ) ≤
          ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖) ∧
      (∀ᶠ x in Bornology.cobounded (EAS.HomogeneousInterpolation.Point n),
        ‖EAS.HomogeneousInterpolation.physicalAlignment σ ρ u x‖ ≤
          (3 * ‖∫ y, ρ y • u y‖ / 2) * ‖x‖ ^ (-σ)) := by
  obtain ⟨ρ, u, hsmoothρ, hsmoothu, hcompρ, hcompu, hnonneg, hne⟩ :=
    exists_smooth_compact_nonzero_momentum n
  have hord := alignment_order_of_nonzero_momentum (n := n) (σ := σ) hs
    hsmoothρ.continuous hsmoothu.continuous hcompu hne
  exact ⟨ρ, u, hsmoothρ, hsmoothu, hcompρ, hcompu, hnonneg, hne, hord.1, hord.2⟩

end EAS.Momentum

#print axioms EAS.Momentum.exists_smooth_compact_nonzero_momentum
#print axioms EAS.Momentum.alignment_order_of_nonzero_momentum
#print axioms EAS.Momentum.exists_smooth_compact_alignment_tail
