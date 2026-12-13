import EAS.ClassicalFlow

namespace EAS.ClassicalStrictPositivity

open MeasureTheory Set

/-- Strictly positive initial density stays strictly positive everywhere,
using the actual onto characteristic flow and exponential transport. -/
theorem density_pos {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hinit : ∀ x, 0 < sol.fields.density ⟨0, le_rfl, hT⟩ x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 < EAS.ClassicalDensityCharacteristics.density sol t x := by
  obtain ⟨X, hX0, hXc, hXd, honto⟩ := EAS.ClassicalFlow.exists_flow_onto sol
  intro t ht x
  obtain ⟨a, rfl⟩ := honto t ht x
  rw [EAS.ClassicalDensityCharacteristics.density_along_characteristic sol (fun s => X s a) (hXc a)
    (fun s hs => (hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) ht, hX0]
  apply mul_pos _ (Real.exp_pos _)
  simpa only [EAS.ClassicalDensityCharacteristics.density,
    EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit a

end EAS.ClassicalStrictPositivity

#print axioms EAS.ClassicalStrictPositivity.density_pos
