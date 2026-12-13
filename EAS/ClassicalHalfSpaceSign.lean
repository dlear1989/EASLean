import EAS.ClassicalVelocityCharacteristics
import EAS.HalfSpacePhysicalSign

namespace EAS.ClassicalHalfSpaceSign

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The classical Euler–alignment solution preserves the transverse
outward sign when its parity and nonnegative density are supplied and
its genuine characteristics cover the halfspace. The reflected equation,
trajectory velocity ODE, coefficient continuity and bounds are derived.
ClassicalInitialSign supplies the flow, positivity and propagated parity
from initial data in the classical W11 class. -/
theorem outward_sign {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1) (j : Fin (d + 1))
    (X : ℝ → EAS.HalfSpaceKernelSource.Positive j → EAS.HalfSpaceKernelSource.Positive j)
    (hXc : ∀ a, ContinuousOn (fun s => (X s a).val) (Icc 0 T))
    (hXd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => (X r a).val)
      (EAS.ClassicalDensityCharacteristics.velocity sol s (X s a).val) s)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hρpos : ∀ t, ∀ y, 0 ≤ sol.fields.density t y)
    (heven : ∀ t, ∀ y, sol.fields.density t (EAS.reflectCoord j y) = sol.fields.density t y)
    (hodd : ∀ t, ∀ y, (sol.fields.velocity t (EAS.reflectCoord j y)) j = -(sol.fields.velocity t y) j)
    (hinit : ∀ x, 0 ≤ x j * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ x j * (EAS.ClassicalDensityCharacteristics.velocity sol t x) j := by
  let ρ := EAS.ClassicalDensityCharacteristics.density sol
  let u := EAS.ClassicalDensityCharacteristics.velocity sol
  let v : ℝ → (OriginSpace d →ᵇ ℝ) := fun t => EAS.AlignmentTime.component j (u t)
  have hρc := EAS.ClassicalInterval.extend_continuous hT sol.fields.density_continuous
  have huc := EAS.ClassicalInterval.extend_continuous hT sol.fields.velocity_continuous
  have hvc : Continuous v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).compLeftContinuousBounded (OriginSpace d)).continuous.comp huc
  have hρi (t : ℝ) (_ : t ∈ Icc 0 T) : Integrable (ρ t) :=
    sol.fields.density_integrable (projIcc 0 T hT t)
  have hL1 (t : ℝ) (_ : t ∈ Icc 0 T) : Tendsto (fun r => ∫ y, |ρ r y - ρ t y|)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hp : Tendsto (projIcc 0 T hT) (𝓝[Icc 0 T] t) (𝓝 (projIcc 0 T hT t)) :=
      continuous_projIcc.continuousWithinAt.tendsto
    exact (sol.fields.density_L1_continuous (projIcc 0 T hT t)).comp hp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρc.continuousOn (s := Icc 0 T))
  have hmass := EAS.DensityMassContinuity.continuousOn_mass (fun t => ρ t) hρi hL1
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hmass
  have h := EAS.HalfSpacePhysicalSign.outward_sign_on_continuous_flow j hT hσ hdim v ρ X
    hvc.continuousOn hρc.continuousOn hρi hL1
    (fun s hs y => ((ρ s).norm_coe_le_norm y).trans (hM s hs))
    (fun s hs => (le_abs_self _).trans (hN s hs))
    (fun s _ => hρpos (projIcc 0 T hT s))
    (fun s _ => heven (projIcc 0 T hT s))
    (fun s _ y => by simpa only [v, EAS.AlignmentTime.component_apply, u, EAS.ClassicalDensityCharacteristics.velocity, EAS.ClassicalInterval.extend] using hodd (projIcc 0 T hT s) y)
    (fun x => by simpa only [v, EAS.AlignmentTime.component_apply, u,
      EAS.ClassicalDensityCharacteristics.velocity, EAS.ClassicalInterval.extend_of_mem hT _ ⟨le_rfl, hT⟩] using hinit x)
    honto hXc (by
      intro a s hs
      simpa only [v, EAS.AlignmentTime.component_apply] using
        EAS.ClassicalVelocityCharacteristics.velocity_along_characteristic sol hσ hdim j
          (fun r => (X r a).val) hs (hXd a s hs))
  simpa only [v, EAS.AlignmentTime.component_apply] using h

end EAS.ClassicalHalfSpaceSign

#print axioms EAS.ClassicalHalfSpaceSign.outward_sign
