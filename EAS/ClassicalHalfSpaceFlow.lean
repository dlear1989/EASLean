import EAS.ClassicalFlow
import EAS.HalfSpaceKernelSource

namespace EAS.ClassicalHalfSpaceFlow

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The actual classical characteristic flow restricted to the positive
halfspace, with continuity, its vector ODE and surjectivity all derived.
Only vanishing of the velocity component on the symmetry plane is needed. -/
theorem exists_flow {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (j : Fin (d + 1))
    (hz : ∀ t, ∀ x, x j = 0 → (sol.fields.velocity t x) j = 0) :
    ∃ Y : ℝ → EAS.HalfSpaceKernelSource.Positive j → EAS.HalfSpaceKernelSource.Positive j,
      (∀ a, ContinuousOn (fun s => (Y s a).val) (Icc 0 T)) ∧
      (∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => (Y r a).val)
        (EAS.ClassicalDensityCharacteristics.velocity sol s (Y s a).val) s) ∧
      (∀ t ∈ Icc 0 T, Function.Surjective (Y t)) := by
  obtain ⟨X, hX0, hXc, hXd, honto⟩ := EAS.ClassicalFlow.exists_halfspace_onto sol j hz
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let Du := EAS.ClassicalInterval.extend hT sol.fields.velocityDeriv
  have hDuc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocityDeriv_continuous
  obtain ⟨K, hK⟩ := EAS.CompactClassicalBounds.exists_uniform_norm_bound Du
    (hDuc.continuousOn (s := Icc 0 T))
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LipschitzWith K (u s) :=
    EAS.ClassicalSpatialBounds.lipschitz_of_derivative_bound (u s) (Du s)
      (sol.fields.velocity_hasFDerivAt (projIcc 0 T hT s))
      (fun y => ((Du s).norm_coe_le_norm y).trans (hK s hs))
  have hpos (a : EAS.HalfSpaceKernelSource.Positive j) (s : ℝ) (hs : s ∈ Icc 0 T) :
      0 < (X s a.val) j := by
    have hc : ContinuousOn (fun r => (X r a.val) j) (Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hXc a.val)
    have hd (r : ℝ) (hr : r ∈ Ioo 0 T) :
        HasDerivAt (fun t => (X t a.val) j) (u r (X r a.val) j) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r (hXd a.val r hr)
    have hb (r : ℝ) (hr : r ∈ Ioo 0 T) :
        |u r (X r a.val) j| ≤ (K : ℝ) * |(X r a.val) j| :=
      EAS.CoordinateFlowGeometry.velocity_coordinate_bound j (u r)
        (hu r ⟨hr.1.le, hr.2.le⟩) (hz (projIcc 0 T hT r)) _
    exact EAS.flow_positive_halfspace hc (by simpa only [hX0] using a.property) hd hb hs
  let clamp : ℝ → ℝ := fun s => (projIcc 0 T hT s : ℝ)
  let Y : ℝ → EAS.HalfSpaceKernelSource.Positive j → EAS.HalfSpaceKernelSource.Positive j :=
    fun s a => ⟨X (clamp s) a.val, hpos a _ (projIcc 0 T hT s).property⟩
  have hfix (s : ℝ) (hs : s ∈ Icc 0 T) : clamp s = s := by
    simp only [clamp, projIcc_of_mem hT hs]
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro a
    have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
    exact ((hXc a.val).comp_continuous hclamp
      (fun s => (projIcc 0 T hT s).property)).continuousOn
  · intro a s hs
    have heq : (fun r => (Y r a).val) =ᶠ[𝓝 s] (fun r => X r a.val) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact congrArg (fun t => X t a.val) (hfix r ⟨hr.1.le, hr.2.le⟩)
    have hd := (hXd a.val s hs).congr_of_eventuallyEq heq
    simpa only [Y, hfix s ⟨hs.1.le, hs.2.le⟩] using hd
  · intro t ht y
    obtain ⟨a, ha, heq⟩ := honto t ht y.val y.property
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    simpa only [Y, hfix t ht] using heq

end EAS.ClassicalHalfSpaceFlow

#print axioms EAS.ClassicalHalfSpaceFlow.exists_flow
