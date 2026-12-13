import EAS.OriginIntegral
import Mathlib.Analysis.ODE.ExistUnique

namespace EAS.BoundedClassicalFlow

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

/-- Bounded globally Lipschitz classical velocity admits a characteristic
on the entire compact time interval, from any initial time in it. -/
theorem exists_characteristic {d : ℕ} {T : ℝ} {K U : ℝ≥0} (hT : 0 ≤ T)
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (hc : ∀ x, ContinuousOn (fun s => u s x) (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ (U : ℝ))
    (τ : Icc (0 : ℝ) T) (x : OriginSpace d) :
    ∃ γ : ℝ → OriginSpace d, γ τ = x ∧ ContinuousOn γ (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (u s (γ s)) (Icc 0 T) s := by
  have hPL : IsPicardLindelof u τ x (U * Real.toNNReal T) 0 U K := by
    constructor
    · intro s hs
      exact (hu s hs).lipschitzOnWith
    · intro y _
      exact hc y
    · intro s hs y _
      exact hb s hs y
    · simp only [NNReal.coe_mul, Real.coe_toNNReal _ hT, NNReal.coe_zero, sub_zero]
      apply mul_le_mul_of_nonneg_left _ U.coe_nonneg
      exact max_le (by linarith [τ.property.1]) (by linarith [τ.property.2])
  obtain ⟨γ, hγ0, hγd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, hγ0, fun s hs => (hγd s hs).continuousWithinAt, hγd⟩

/-- The selected forward characteristics cover the whole space at every
time, using a backward characteristic and uniqueness. -/
theorem exists_flow_onto {d : ℕ} {T : ℝ} {K U : ℝ≥0} (hT : 0 ≤ T)
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (hc : ∀ x, ContinuousOn (fun s => u s x) (Icc 0 T))
    (hb : ∀ s ∈ Icc 0 T, ∀ x, ‖u s x‖ ≤ (U : ℝ)) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧ (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a) (u s (X s a)) (Icc 0 T) s) ∧
      (∀ t ∈ Icc 0 T, Function.Surjective (X t)) := by
  classical
  have hex (a : OriginSpace d) := exists_characteristic hT u hu hc hb ⟨0, le_rfl, hT⟩ a
  choose γ hγ0 hγc hγd using hex
  let X : ℝ → OriginSpace d → OriginSpace d := fun s a => γ a s
  refine ⟨X, hγ0, hγc, hγd, ?_⟩
  intro t ht y
  obtain ⟨β, hβt, hβc, hβd⟩ := exists_characteristic hT u hu hc hb ⟨t, ht⟩ y
  have hright (f : ℝ → OriginSpace d)
      (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (u s (f s)) (Icc 0 T) s)
      (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt f (u s (f s)) (Ici s) s := by
    apply (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
    exact ⟨hs.1.trans hr, hrt.le⟩
  have heq : EqOn (γ (β 0)) β (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun s hs => (hu s ⟨hs.1, hs.2.le⟩).lipschitzOnWith)
      (hγc (β 0)) (hright _ (hγd (β 0))) (fun _ _ => mem_univ _)
      hβc (hright _ hβd) (fun _ _ => mem_univ _) (hγ0 (β 0))
  exact ⟨β 0, (heq ht).trans hβt⟩

end EAS.BoundedClassicalFlow

#print axioms EAS.BoundedClassicalFlow.exists_flow_onto
