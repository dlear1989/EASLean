import EAS.OriginConvolution
import EAS.OriginComparison
import EAS.OriginCutoffLimit
import EAS.OriginVelocity

namespace EAS.OriginAssembly

open Set MeasureTheory Filter
open scoped Topology

/-- The actual coordinate flux appearing in the origin identities. -/
noncomputable def coordinateFlux {d : ℕ} (σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d)
    (j : Fin (d + 1)) : ℝ :=
  ∫ y, (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2))

/-- The first velocity component restricted to the first coordinate axis.
Thus its derivative at zero is the longitudinal derivative in the article. -/
noncomputable def axisVelocity {d : ℕ}
    (u : ℝ → OriginSpace d → OriginSpace d) (t x : ℝ) : ℝ :=
  (u t (x • EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0

/-- Finite-dimensional expansion of the full density flux. Absolute
integrability of the coordinate terms is an explicit hypothesis. -/
theorem total_flux_eq_sum {d : ℕ} (σ : ℝ)
    (ρ : OriginSpace d → ℝ) (u : OriginSpace d → OriginSpace d)
    (hi : ∀ j : Fin (d + 1), Integrable (fun y : OriginSpace d =>
      (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2)))) :
    (∫ y : OriginSpace d,
      (∑ j, y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2))) =
      ∑ j, coordinateFlux σ ρ u j := by
  have heq : (fun y : OriginSpace d =>
      (∑ j, y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2))) =
      fun y => ∑ j, (y j * (u y) j) * ρ y / (‖y‖ ^ (σ + 2)) := by
    funext y
    rw [Finset.sum_mul, Finset.sum_div]
  rw [heq, integral_finsetSum _ (fun j _ => hi j)]
  rfl

/-- Assemble the scalar comparison from the longitudinal identity and
integrated density identity, with b and every flux defined by their
actual spatial integrals. Neither b ≥ 0 nor transverse-flux signs nor
a separate derivative identity for b are assumed. The analytic origin
identities still need to be obtained from the PDE before applying this. -/
theorem compression_of_integrated_origin_equations
    {d : ℕ} {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ)
    (ρ : ℝ → OriginSpace d → ℝ)
    (u : ℝ → OriginSpace d → OriginSpace d) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc 0 t))
    (hρ : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, 0 ≤ ρ s y)
    (hout : ∀ s ∈ Ioo 0 t, ∀ j : Fin d,
      ∀ᵐ y ∂volume, 0 ≤ y j.succ * (u s y) j.succ)
    (hzero : a 0 + originConvolution σ (ρ 0) < 0)
    (hda : ∀ s ∈ Ioo 0 t, HasDerivAt a
      (-(a s)^2 - originConvolution σ (ρ s) * a s +
        σ * coordinateFlux σ (ρ s) (u s) 0) s)
    (hflux : ContinuousOn
      (fun s => -σ * ∑ j, coordinateFlux σ (ρ s) (u s) j) (Icc 0 t))
    (hdbIntegrated : ∀ r ∈ Icc 0 t,
      originConvolution σ (ρ r) - originConvolution σ (ρ 0) =
        ∫ s in (0 : ℝ)..r, -σ * ∑ j, coordinateFlux σ (ρ s) (u s) j) :
    t < 1 / (-(a 0 + originConvolution σ (ρ 0))) ∧
      0 < 1 + t * (a 0 + originConvolution σ (ρ 0)) ∧
      a t ≤ a t + originConvolution σ (ρ t) ∧
      a t + originConvolution σ (ρ t) ≤
        (a 0 + originConvolution σ (ρ 0)) /
          (1 + t * (a 0 + originConvolution σ (ρ 0))) := by
  obtain ⟨hb, hdb⟩ := EAS.origin_regular_of_integrated_flux ht hflux hdbIntegrated
  have hbpos (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ originConvolution σ (ρ s) :=
    EAS.originConvolution_nonneg (hρ s hs)
  have htrans (s : ℝ) (hs : s ∈ Ioo 0 t) (j : Fin d) :
      0 ≤ coordinateFlux σ (ρ s) (u s) j.succ :=
    EAS.OriginCancellation.coordinate_integral_nonneg j.succ σ (u s) (ρ s)
      (hout s hs j) (hρ s ⟨hs.1.le, hs.2.le⟩)
  have htime := EAS.OriginComparison.time_bound_of_coordinate_identities
    ht hσ ha hb hzero hda hdb
    (fun s hs => hbpos s ⟨hs.1.le, hs.2.le⟩) htrans
  exact ⟨htime.2, EAS.OriginComparison.compression_of_coordinate_identities
    ht hσ ha hb hzero hda hdb hbpos htrans⟩

/-- A compact-interval endpoint of block A, starting from the velocity
and density equations integrated in time. The temporal identity for a is
now derived by differentiation under the time integral. The local bounds
and spatial derivative of F must come from the alignment-gradient lemma
and the classical solution regularity; no PDE structure is hidden here. -/
theorem compression_from_integrated_equations
    {d : ℕ} {t σ r L : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) (hr : 0 < r)
    (ρ : ℝ → OriginSpace d → ℝ)
    (u : ℝ → OriginSpace d → OriginSpace d) (a : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ)
    (hV : ∀ s ∈ Icc 0 t, HasDerivAt (axisVelocity u s) (a s) 0)
    (hsource : ContinuousOn (fun s =>
      -(a s)^2 - originConvolution σ (ρ s) * a s +
        σ * coordinateFlux σ (ρ s) (u s) 0) (Icc 0 t))
    (hF : ∀ x ∈ Metric.ball (0 : ℝ) r, ContinuousOn (F x) (Icc 0 t))
    (hLip : ∀ s ∈ Icc 0 t,
      LipschitzOnWith (Real.nnabs L) (fun x => F x s) (Metric.ball 0 r))
    (hD : ∀ s ∈ Icc 0 t, HasDerivAt (fun x => F x s)
      (-(a s)^2 - originConvolution σ (ρ s) * a s +
        σ * coordinateFlux σ (ρ s) (u s) 0) 0)
    (hVelocity : ∀ s ∈ Icc 0 t, ∀ᶠ x in nhds (0 : ℝ),
      axisVelocity u s x - axisVelocity u 0 x = ∫ z in (0 : ℝ)..s, F x z)
    (hρ : ∀ s ∈ Icc 0 t, ∀ᵐ y ∂volume, 0 ≤ ρ s y)
    (hout : ∀ s ∈ Ioo 0 t, ∀ j : Fin d,
      ∀ᵐ y ∂volume, 0 ≤ y j.succ * (u s y) j.succ)
    (hzero : a 0 + originConvolution σ (ρ 0) < 0)
    (hflux : ContinuousOn
      (fun s => -σ * ∑ j, coordinateFlux σ (ρ s) (u s) j) (Icc 0 t))
    (hDensity : ∀ s ∈ Icc 0 t,
      originConvolution σ (ρ s) - originConvolution σ (ρ 0) =
        ∫ z in (0 : ℝ)..s, -σ * ∑ j, coordinateFlux σ (ρ z) (u z) j) :
    t < 1 / (-(a 0 + originConvolution σ (ρ 0))) ∧
      0 < 1 + t * (a 0 + originConvolution σ (ρ 0)) ∧
      a t ≤ a t + originConvolution σ (ρ t) ∧
      a t + originConvolution σ (ρ t) ≤
        (a 0 + originConvolution σ (ρ 0)) /
          (1 + t * (a 0 + originConvolution σ (ρ 0))) := by
  obtain ⟨ha, hda⟩ := EAS.OriginVelocity.derivative_from_integrated_velocity
    ht hr (axisVelocity u) a _ F hV hsource hF hLip hD hVelocity
  exact compression_of_integrated_origin_equations ht hσ ρ u a
    ha hρ hout hzero hda hflux hDensity

end EAS.OriginAssembly

#print axioms EAS.OriginAssembly.compression_of_integrated_origin_equations

#print axioms EAS.OriginAssembly.compression_from_integrated_equations

#print axioms EAS.OriginAssembly.total_flux_eq_sum
