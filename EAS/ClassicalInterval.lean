import EAS.ClassicalBlockA

namespace EAS.ClassicalInterval

open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

/-- The classical spatial fields live on the actual compact time interval,
with the C_b^1 density and C_b^2 velocity norms from the manuscript. -/
structure Fields (d : ℕ) (T : ℝ) where
  density : Icc (0 : ℝ) T → (OriginSpace d →ᵇ ℝ)
  densityDeriv : Icc (0 : ℝ) T → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ))
  velocity : Icc (0 : ℝ) T → (OriginSpace d →ᵇ OriginSpace d)
  velocityDeriv : Icc (0 : ℝ) T → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
  velocitySecond : Icc (0 : ℝ) T → EAS.BoundedClassicalHessian d
  density_continuous : Continuous density
  densityDeriv_continuous : Continuous densityDeriv
  velocity_continuous : Continuous velocity
  velocityDeriv_continuous : Continuous velocityDeriv
  velocitySecond_continuous : Continuous velocitySecond
  density_integrable : ∀ t, Integrable (density t)
  density_L1_continuous : ∀ t, Tendsto (fun r => ∫ y, |density r y - density t y|) (𝓝 t) (𝓝 0)
  density_hasFDerivAt : ∀ t y, HasFDerivAt (density t) (densityDeriv t y) y
  velocity_hasFDerivAt : ∀ t y, HasFDerivAt (velocity t) (velocityDeriv t y) y
  velocityDeriv_hasFDerivAt : ∀ t y, HasFDerivAt (velocityDeriv t) (velocitySecond t y) y

/-- Canonical constant extension outside the interval. This is purely a
representation device and adds no assumptions about a longer solution. -/
noncomputable def extend {F : Type*} {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T → F) (s : ℝ) : F :=
  f (projIcc 0 T hT s)

theorem extend_continuous {F : Type*} [TopologicalSpace F] {T : ℝ} (hT : 0 ≤ T)
    {f : Icc (0 : ℝ) T → F} (hf : Continuous f) : Continuous (extend hT f) :=
  hf.comp continuous_projIcc

@[simp] theorem extend_of_mem {F : Type*} {T : ℝ} (hT : 0 ≤ T)
    (f : Icc (0 : ℝ) T → F) {s : ℝ} (hs : s ∈ Icc 0 T) : extend hT f s = f ⟨s, hs⟩ := by
  simp only [extend, projIcc_of_mem hT hs]

/-- A classical solution on the compact interval. The PDEs are the
pointwise density and velocity equations, not origin identities. -/
structure Solution (d : ℕ) (T : ℝ) (hT : 0 ≤ T) (σ : ℝ) where
  fields : Fields d T
  density_equation : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt
    (fun z => extend (F := OriginSpace d →ᵇ ℝ) hT fields.density z y)
    (EAS.ClassicalDensitySource.source (extend (F := OriginSpace d →ᵇ ℝ) hT fields.density)
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)) hT fields.densityDeriv) (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity)
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) hT fields.velocityDeriv) (s, y)) s
  velocity_equation : ∀ s ∈ Ioo 0 T, ∀ x, ∀ j : Fin (d + 1), HasDerivAt
    (fun z => (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity z x) j)
    (EAS.AlignmentIntegrability.alignment σ (extend (F := OriginSpace d →ᵇ ℝ) hT fields.density s)
      (EAS.AlignmentTime.component j (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity s)) x -
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) hT fields.velocityDeriv s x (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity s x)) j) s

/-- The longitudinal coefficient at an actual time in the interval. -/
noncomputable def longitudinal {d : ℕ} {T : ℝ} (f : Fields d T) (s : Icc (0 : ℝ) T) : ℝ :=
  (f.velocityDeriv s 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0

/-- Block A on the manuscript's compact classical interval. All analytic
identities and bounds are derived from the classical fields and PDEs.
The propagated symmetries, density positivity and transversal sign are
exactly the remaining inputs from B and C. -/
theorem compression {d : ℕ} {T σ : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hdim : σ < (d : ℝ) + 1) (sol : Solution d T hT σ)
    (hu0 : ∀ t, sol.fields.velocity t 0 = 0)
    (heven : ∀ t, ∀ j : Fin d, ∀ s,
      (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis (-s))) j.succ =
        (sol.fields.velocity t (EAS.OriginLongitudinalFields.axis s)) j.succ)
    (hρpos : ∀ t, ∀ y, 0 ≤ sol.fields.density t y)
    (hout : ∀ t, ∀ j : Fin d, ∀ y, 0 ≤ y j.succ * (sol.fields.velocity t y) j.succ)
    (hzero : longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩) < 0) :
    T < 1 / (-(longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
      EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) ∧
      0 < 1 + T * (longitudinal sol.fields ⟨0, le_rfl, hT⟩ +
        EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩)) ∧
      longitudinal sol.fields ⟨T, hT, le_rfl⟩ ≤
        longitudinal sol.fields ⟨T, hT, le_rfl⟩ + EAS.originConvolution σ (sol.fields.density ⟨T, hT, le_rfl⟩) ∧
      longitudinal sol.fields ⟨T, hT, le_rfl⟩ + EAS.originConvolution σ (sol.fields.density ⟨T, hT, le_rfl⟩) ≤
        (longitudinal sol.fields ⟨0, le_rfl, hT⟩ + EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩)) /
          (1 + T * (longitudinal sol.fields ⟨0, le_rfl, hT⟩ + EAS.originConvolution σ (sol.fields.density ⟨0, le_rfl, hT⟩))) := by
  let f := sol.fields
  let ρ := extend (F := OriginSpace d →ᵇ ℝ) hT f.density
  let Dρ := extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)) hT f.densityDeriv
  let u := extend (F := OriginSpace d →ᵇ OriginSpace d) hT f.velocity
  let Du := extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) hT f.velocityDeriv
  let DDu := extend (F := EAS.BoundedClassicalHessian d) hT f.velocitySecond
  have hρc := extend_continuous hT f.density_continuous
  have huc := extend_continuous hT f.velocity_continuous
  have hDρc := extend_continuous hT f.densityDeriv_continuous
  have hDuc := extend_continuous hT f.velocityDeriv_continuous
  have hDDuc := extend_continuous hT f.velocitySecond_continuous
  have hρm : Measurable (fun p : ℝ × OriginSpace d => ρ p.1 p.2) := by
    have he : Continuous (fun q : (OriginSpace d →ᵇ ℝ) × OriginSpace d => q.1 q.2) := continuous_eval
    exact (he.comp ((hρc.comp continuous_fst).prodMk continuous_snd)).measurable
  have hum : Measurable (fun p : ℝ × OriginSpace d => u p.1 p.2) := by
    have he : Continuous (fun q : (OriginSpace d →ᵇ OriginSpace d) × OriginSpace d => q.1 q.2) := continuous_eval
    exact (he.comp ((huc.comp continuous_fst).prodMk continuous_snd)).measurable
  have hL1 (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun z => ∫ y, |ρ z y - ρ s y|)
      (𝓝[Icc 0 T] s) (𝓝 0) := by
    have hp : Tendsto (projIcc 0 T hT) (𝓝[Icc 0 T] s) (𝓝 (projIcc 0 T hT s)) :=
      continuous_projIcc.continuousWithinAt.tendsto
    exact (f.density_L1_continuous (projIcc 0 T hT s)).comp hp
  have h := EAS.ClassicalBlockA.compression hT hσ hdim ρ Dρ u Du DDu hρm hum
    hρc.continuousOn hDρc.continuousOn huc.continuousOn hDuc.continuousOn hDDuc.continuousOn
    (fun s _ => f.density_integrable (projIcc 0 T hT s)) hL1
    (fun s _ => f.density_hasFDerivAt (projIcc 0 T hT s))
    (fun s _ => f.velocity_hasFDerivAt (projIcc 0 T hT s))
    (fun s _ => f.velocityDeriv_hasFDerivAt (projIcc 0 T hT s))
    sol.density_equation (fun s hs x => sol.velocity_equation s hs x 0)
    (fun s _ => hu0 (projIcc 0 T hT s))
    (fun s _ => heven (projIcc 0 T hT s))
    (fun s _ => Filter.Eventually.of_forall (hρpos (projIcc 0 T hT s)))
    (fun s _ j => Filter.Eventually.of_forall (hout (projIcc 0 T hT s) j))
    (by simpa only [ρ, Du, extend_of_mem hT _ ⟨le_rfl, hT⟩, EAS.ClassicalOriginVelocity.coefficient,
      longitudinal, f] using hzero)
  simpa only [ρ, Du, extend_of_mem hT _ ⟨le_rfl, hT⟩, extend_of_mem hT _ ⟨hT, le_rfl⟩,
    EAS.ClassicalOriginVelocity.coefficient, longitudinal, f] using h

end EAS.ClassicalInterval

#print axioms EAS.ClassicalInterval.compression
