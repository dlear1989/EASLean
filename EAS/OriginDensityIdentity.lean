import EAS.OriginWeakDensity

namespace EAS.OriginDensityIdentity

open MeasureTheory Set Filter
open scoped NNReal Topology

/-- Canonical scales remove any auxiliary cutoff-sequence assumption
from the density identity. -/
theorem integrated {d : ℕ} {σ t M N U : ℝ} {K : ℝ≥0}
    {ρ : ℝ → OriginSpace d → ℝ} {u : ℝ → OriginSpace d → OriginSpace d}
    (ht : 0 ≤ t) (hσ : 0 < σ) (hdim : σ < (d : ℝ) + 1)
    (hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2))
    (hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2))
    (hρ : ∀ s ∈ Icc 0 t, Integrable (ρ s))
    (hM : ∀ s ∈ Icc 0 t, ∀ y, |ρ s y| ≤ M)
    (hN : ∀ s ∈ Icc 0 t, (∫ y, |ρ s y|) ≤ N)
    (hu : ∀ s ∈ Icc 0 t, LipschitzWith K (u s))
    (hu0 : ∀ s ∈ Icc 0 t, u s 0 = 0)
    (hU : ∀ s ∈ Icc 0 t, ∀ y, ‖u s y‖ ≤ U)
    (hweak : EAS.OriginWeakDensity.TestedContinuity t ρ u) :
    EAS.originConvolution σ (ρ t) - EAS.originConvolution σ (ρ 0) =
      ∫ s in (0 : ℝ)..t, -σ * ∑ j : Fin (d + 1), EAS.OriginAssembly.coordinateFlux σ (ρ s) (u s) j := by
  let r : ℕ → ℝ := fun k => (k : ℝ) + 1
  let e : ℕ → ℝ := fun k => (r k)⁻¹
  have rp (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have ep (k : ℕ) : 0 < e k := inv_pos.mpr (rp k)
  have ri : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ez : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ri
  have hid := EAS.OriginWeakDensity.integrated_identity ht hσ hdim ep rp ez ri
    hρm hum hρ hM hN hu hu0 hU hweak
  refine hid.trans ?_
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  have hi (j : Fin (d + 1)) : Integrable
      (EAS.OriginFluxBound.term j σ (ρ s) (u s)) :=
    (EAS.OriginFluxBound.integral_abs_bound j hσ.le hdim (hρ s hs) (hM s hs)
      (hu s hs) (hu0 s hs)).1
  change (∫ y, -σ * ∑ j : Fin (d + 1), EAS.OriginFluxBound.term j σ (ρ s) (u s) y) = _
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
  rfl

end EAS.OriginDensityIdentity

#print axioms EAS.OriginDensityIdentity.integrated
