import EAS.Riccati
import EAS.OriginCancellation
import EAS.Continuation
import EAS.MaximalLifespan

namespace EAS.OriginComparison

open Set

/-- Cancel the longitudinal coordinate flux and apply Riccati. No sign
condition on the longitudinal velocity or its flux is needed. -/
theorem time_bound_of_coordinate_identities
    {d : ℕ} {a b : ℝ → ℝ} {I : ℝ → Fin (d + 1) → ℝ} {σ t : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (hzero : a 0 + b 0 < 0)
    (hda : ∀ s ∈ Ioo 0 t,
      HasDerivAt a (-(a s)^2 - b s * a s + σ * I s 0) s)
    (hdb : ∀ s ∈ Ioo 0 t, HasDerivAt b (-σ * ∑ j, I s j) s)
    (hbpos : ∀ s ∈ Ioo 0 t, 0 ≤ b s)
    (htrans : ∀ s ∈ Ioo 0 t, ∀ j : Fin d, 0 ≤ I s j.succ) :
    t ≤ 1 / (-(a 0 + b 0)) - 1 / (-(a t + b t)) ∧
      t < 1 / (-(a 0 + b 0)) := by
  apply EAS.origin_time_bound (g := fun s => a s + b s)
    (dg := fun s => -a s * (a s + b s) - σ * ∑ j : Fin d, I s j.succ)
    (a := a) (b := b) ht (ha.add hb) ha hzero
  · intro s hs
    exact EAS.OriginCancellation.combined_origin_derivative (I s) (hda s hs) (hdb s hs)
  · intro s hs
    have hp : 0 ≤ ∑ j : Fin d, I s j.succ :=
      Finset.sum_nonneg (fun j _ => htrans s hs j)
    nlinarith only [mul_nonneg hσ hp]
  · intro s _
    ring
  · exact hbpos

/-- The combined quantity stays strictly negative, including endpoints. -/
theorem combined_neg_of_coordinate_identities
    {d : ℕ} {a b : ℝ → ℝ} {I : ℝ → Fin (d + 1) → ℝ} {σ T : ℝ}
    (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hzero : a 0 + b 0 < 0)
    (hda : ∀ s ∈ Ioo 0 T,
      HasDerivAt a (-(a s)^2 - b s * a s + σ * I s 0) s)
    (hdb : ∀ s ∈ Ioo 0 T, HasDerivAt b (-σ * ∑ j, I s j) s)
    (htrans : ∀ s ∈ Ioo 0 T, ∀ j : Fin d, 0 ≤ I s j.succ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : a t + b t < 0 := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :=
    EAS.OriginCancellation.combined_origin_derivative (I s) (hda s hs) (hdb s hs)
  have h := EAS.continuation_differential (a := fun s => -a s)
    ha.neg (ha.add hb) (fun s hs => (hd s hs).differentiableAt)
    (fun s hs => by
      change deriv (fun r => a r + b r) s ≤ -a s * (a s + b s)
      rw [(hd s hs).deriv]
      have hp : 0 ≤ ∑ j : Fin d, I s j.succ :=
        Finset.sum_nonneg (fun j _ => htrans s hs j)
      nlinarith only [mul_nonneg hσ hp]) ht
  exact h.trans_lt (mul_neg_of_neg_of_pos hzero (Real.exp_pos _))

/-- The quantitative compression estimate in `eq:compression`. -/
theorem compression_of_coordinate_identities
    {d : ℕ} {a b : ℝ → ℝ} {I : ℝ → Fin (d + 1) → ℝ} {σ t : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (hzero : a 0 + b 0 < 0)
    (hda : ∀ s ∈ Ioo 0 t,
      HasDerivAt a (-(a s)^2 - b s * a s + σ * I s 0) s)
    (hdb : ∀ s ∈ Ioo 0 t, HasDerivAt b (-σ * ∑ j, I s j) s)
    (hbpos : ∀ s ∈ Icc 0 t, 0 ≤ b s)
    (htrans : ∀ s ∈ Ioo 0 t, ∀ j : Fin d, 0 ≤ I s j.succ) :
    0 < 1 + t * (a 0 + b 0) ∧
      a t ≤ a t + b t ∧
      a t + b t ≤ (a 0 + b 0) / (1 + t * (a 0 + b 0)) := by
  have htime := time_bound_of_coordinate_identities ht hσ ha hb hzero hda hdb
    (fun s hs => hbpos s ⟨hs.1.le, hs.2.le⟩) htrans
  have hneg := combined_neg_of_coordinate_identities hσ ha hb hzero hda hdb htrans
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  have hg0 : 0 < -(a 0 + b 0) := neg_pos.mpr hzero
  have hgt : 0 < -(a t + b t) := neg_pos.mpr hneg
  have hden : 0 < 1 + t * (a 0 + b 0) := by
    have hmul := (lt_div_iff₀ hg0).mp htime.2
    nlinarith
  refine ⟨hden, le_add_of_nonneg_right (hbpos t ⟨ht, le_rfl⟩), ?_⟩
  apply (le_div_iff₀ hden).mpr
  have hrec : 1 / (-(a t + b t)) ≤
      (1 + t * (a 0 + b 0)) / (-(a 0 + b 0)) := by
    have heq : (1 + t * (a 0 + b 0)) / (-(a 0 + b 0)) =
        1 / (-(a 0 + b 0)) - t := by
      field_simp [hzero.ne]
      ring
    rw [heq]
    linarith [htime.1]
  have hcross := (div_le_div_iff₀ hgt hg0).mp hrec
  nlinarith

/-- The scalar origin identities bound the maximal lifespan even when it
is initially allowed to be infinite. These remain hypotheses here; this
theorem does not claim to derive the identities from the Euler equations. -/
theorem lifespan_le_of_coordinate_identities
    {d : ℕ} {T : WithTop ℝ} {a b : ℝ → ℝ}
    {I : ℝ → Fin (d + 1) → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hzero : a 0 + b 0 < 0)
    (ha : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ContinuousOn a (Icc 0 t))
    (hb : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ContinuousOn b (Icc 0 t))
    (hda : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < T →
      HasDerivAt a (-(a s)^2 - b s * a s + σ * I s 0) s)
    (hdb : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < T →
      HasDerivAt b (-σ * ∑ j, I s j) s)
    (hbpos : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < T → 0 ≤ b s)
    (htrans : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < T →
      ∀ j : Fin d, 0 ≤ I s j.succ) :
    T ≤ ((1 / (-(a 0 + b 0)) : ℝ) : WithTop ℝ) := by
  apply EAS.MaximalLifespan.lifespan_le_reciprocal hzero
  intro t ht htT
  have hsub (s : ℝ) (hs : s ∈ Ioo 0 t) : (s : WithTop ℝ) < T :=
    lt_trans (by exact_mod_cast hs.2) htT
  exact (time_bound_of_coordinate_identities ht hσ (ha t ht htT) (hb t ht htT)
    hzero (fun s hs => hda s hs.1 (hsub s hs))
    (fun s hs => hdb s hs.1 (hsub s hs))
    (fun s hs => hbpos s hs.1 (hsub s hs))
    (fun s hs => htrans s hs.1 (hsub s hs))).2

end EAS.OriginComparison

#print axioms EAS.OriginComparison.time_bound_of_coordinate_identities
#print axioms EAS.OriginComparison.combined_neg_of_coordinate_identities
#print axioms EAS.OriginComparison.compression_of_coordinate_identities
#print axioms EAS.OriginComparison.lifespan_le_of_coordinate_identities
