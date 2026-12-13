import EAS.AlignmentContinuity
import EAS.ClassicalDensitySource

namespace EAS.AlignmentTime

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

noncomputable def component {d : ℕ} (j : Fin (d + 1))
    (u : OriginSpace d →ᵇ OriginSpace d) : OriginSpace d →ᵇ ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).compLeftContinuousBounded (OriginSpace d) u

@[simp] theorem component_apply {d : ℕ} (j : Fin (d + 1))
    (u : OriginSpace d →ᵇ OriginSpace d) (y : OriginSpace d) :
    component j u y = (u y) j := rfl

/-- Temporal continuity of alignment at every spatial point, deduced
from the density and velocity norms of the classical solution class. -/
theorem continuousOn_alignment {d : ℕ} {σ T : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ v : ℝ → (OriginSpace d →ᵇ ℝ))
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (hvc : ContinuousOn v (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (x : OriginSpace d) :
    ContinuousOn (fun s => EAS.AlignmentIntegrability.alignment σ (ρ s) (v s) x) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro s
  have hval : Tendsto (fun r : Icc (0 : ℝ) T => (r : ℝ)) (𝓝 s) (𝓝[Icc 0 T] (s : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Filter.Eventually.of_forall (fun r => r.property)⟩
  exact EAS.AlignmentContinuity.tendsto_alignment hσ hdim
    (fun r : Icc (0 : ℝ) T => ρ r) (fun r : Icc (0 : ℝ) T => v r) (ρ s) (v s)
    (fun r => hρ r r.property) (hρ s s.property)
    hρc.domRestrict.continuousAt hvc.domRestrict.continuousAt ((hL1 s s.property).comp hval) x

/-- The actual first component of alignment minus convection. -/
noncomputable def source {d : ℕ} (σ : ℝ)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (x : OriginSpace d) (s : ℝ) : ℝ :=
  EAS.AlignmentIntegrability.alignment σ (ρ s) (component 0 (u s)) x - (Du s x (u s x)) 0

/-- Source continuity in time is a consequence of the actual classical
field topology; it is no longer an independent PDE-source hypothesis. -/
theorem continuousOn_source {d : ℕ} {σ T : ℝ}
    (hσ : 0 ≤ σ) (hdim : σ < (d : ℝ) + 1)
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ)) (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (hρ : ∀ s ∈ Icc 0 T, Integrable (ρ s))
    (hρc : ContinuousOn ρ (Icc 0 T)) (huc : ContinuousOn u (Icc 0 T))
    (hDuc : ContinuousOn Du (Icc 0 T))
    (hL1 : ∀ s ∈ Icc 0 T, Tendsto (fun r => ∫ y, |ρ r y - ρ s y|) (𝓝[Icc 0 T] s) (𝓝 0))
    (x : OriginSpace d) : ContinuousOn (source σ ρ u Du x) (Icc 0 T) := by
  have hcomp : ContinuousOn (fun s => component (0 : Fin (d + 1)) (u s)) (Icc 0 T) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).compLeftContinuousBounded
      (OriginSpace d)).continuous.comp_continuousOn huc
  have hA := continuousOn_alignment hσ hdim ρ _ hρ hρc hcomp hL1 x
  have hU := (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp_continuousOn huc
  have hD := (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp_continuousOn hDuc
  exact hA.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).continuous.comp_continuousOn
    (hD.clm_apply hU))

end EAS.AlignmentTime

#print axioms EAS.AlignmentTime.continuousOn_source
