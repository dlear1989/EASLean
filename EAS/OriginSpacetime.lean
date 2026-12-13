import EAS.OriginTruncation

namespace EAS

open MeasureTheory Filter
open scoped Topology

/-- Remove spatial cutoffs in the space-time flux under absolute product
integrability. The time measure may already be restricted to [0,t]. -/
theorem origin_spacetime_truncation_limit {d : ℕ}
    {μ : Measure ℝ} [SFinite μ] {F : ℝ × OriginSpace d → ℝ}
    {e r : ℕ → ℝ}
    (ep : ∀ k, 0 < e k) (rp : ∀ k, 0 < r k)
    (ez : Tendsto e atTop (𝓝 0)) (ri : Tendsto r atTop atTop)
    (hF : Integrable F (μ.prod volume)) (hzero : ∀ s, F (s, 0) = 0) :
    Tendsto (fun k => ∫ s, ∫ y : OriginSpace d,
      cutoffPair (ep k) (rp k) y * F (s, y) ∂volume ∂μ) atTop
      (𝓝 (∫ s, ∫ y : OriginSpace d, F (s, y) ∂volume ∂μ)) := by
  let w : ℕ → ℝ × OriginSpace d → ℝ :=
    fun k p => cutoffPair (ep k) (rp k) p.2
  have hw (k : ℕ) : Measurable (w k) :=
    (cutoffPair_smooth (ep k) (rp k)).continuous.measurable.comp measurable_snd
  have hb (k : ℕ) (p : ℝ × OriginSpace d) : |w k p| ≤ 1 := by
    have h := cutoffPair_bounds (ep k) (rp k) p.2
    exact (abs_of_nonneg h.1).trans_le h.2
  have hlim := integral_cutoff_limit hF hw hb (by
    filter_upwards with p
    intro hp
    have hp0 : p.2 ≠ 0 := by
      intro hz
      have hpair : p = (p.1, 0) := Prod.ext rfl hz
      exact hp ((congrArg F hpair).trans (hzero p.1))
    exact cutoffPair_eventually_one ep rp ez ri hp0)
  have hInt (k : ℕ) : Integrable (fun p => w k p * F p) (μ.prod volume) :=
    hF.bdd_mul (hw k).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hb k p))
  simp_rw [MeasureTheory.integral_prod _ (hInt _), MeasureTheory.integral_prod _ hF] at hlim
  exact hlim

end EAS

#print axioms EAS.origin_spacetime_truncation_limit
