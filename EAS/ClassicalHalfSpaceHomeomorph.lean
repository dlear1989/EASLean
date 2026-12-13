import EAS.ClassicalFlowHomeomorph
import EAS.HalfSpaceKernelSource

namespace EAS.ClassicalHalfSpaceHomeomorph

open MeasureTheory Set
open scoped NNReal Topology BoundedContinuousFunction

/-- The classical flow restricts to a homeomorphism of every positive
halfspace whose boundary coordinate velocity is zero. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (j : Fin (d + 1))
    (hz : ∀ t, ∀ x, x j = 0 → (sol.fields.velocity t x) j = 0) :
    ∃ X : ℝ → OriginSpace d → OriginSpace d,
      (∀ a, X 0 a = a) ∧
      (∀ a, ContinuousOn (fun s => X s a) (Icc 0 T)) ∧
      (∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => X r a)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a)) s) ∧
      (∀ t ∈ Icc 0 T, ∃ e : EAS.HalfSpaceKernelSource.Positive j ≃ₜ
          EAS.HalfSpaceKernelSource.Positive j, ∀ a, (e a).val = X t a.val) := by
  obtain ⟨X, _, hX0, hXc, hXd, he⟩ := EAS.ClassicalFlowHomeomorph.exists_flow sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du
    (hDuc.continuousOn (s := Icc 0 T))
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
      (fun y => ((Du s).norm_coe_le_norm y).trans (hK s hs))
  have hd (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => X r a) (u s (X s a)) s :=
    (hXd a s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have honto (t : ℝ) (ht : t ∈ Icc 0 T) : Function.Surjective (X t) := by
    obtain ⟨e, heq, _, _⟩ := he t ht
    have heq' : (fun a => e a) = X t := funext heq
    rw [← heq']
    exact e.surjective
  have hpre := EAS.CoordinateFlowGeometry.positive_halfspace_onto j X (fun s => u s)
    hXc hd hX0 hu (fun s _ => hz (projIcc 0 T hT s)) honto
  have hpos (a : OriginSpace d) (ha : 0 < a j) (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 < (X t a) j := by
    have hc := (EuclideanSpace.proj j).continuous.comp_continuousOn (hXc a)
    have hder (s : ℝ) (hs : s ∈ Ioo 0 T) :=
      (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt s (hd a s hs)
    have hb (s : ℝ) (hs : s ∈ Ioo 0 T) : |u s (X s a) j| ≤ (K : ℝ) * |(X s a) j| :=
      EAS.CoordinateFlowGeometry.velocity_coordinate_bound j (u s)
        (hu s ⟨hs.1.le, hs.2.le⟩) (hz (projIcc 0 T hT s)) _
    exact EAS.flow_positive_halfspace hc (by simpa only [Function.comp_def, PiLp.proj_apply, hX0] using ha) hder hb ht
  refine ⟨X, hX0, hXc, hd, ?_⟩
  intro t ht
  obtain ⟨e, heq, _, _⟩ := he t ht
  have hiff (a : OriginSpace d) : 0 < a j ↔ 0 < (e a) j := by
    rw [heq]
    constructor
    · exact fun ha => hpos a ha t ht
    · intro ha
      obtain ⟨b, hb, hba⟩ := hpre t ht (X t a) ha
      have hba' : b = a := e.injective (by simpa only [heq] using hba)
      simpa only [hba'] using hb
  exact ⟨e.subtype hiff, fun a => heq a.val⟩

end EAS.ClassicalHalfSpaceHomeomorph

#print axioms EAS.ClassicalHalfSpaceHomeomorph.exists_flow
