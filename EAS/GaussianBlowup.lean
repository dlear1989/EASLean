import EAS.GaussianData
import EAS.ClassicalBlowup

namespace EAS.GaussianBlowup

open MeasureTheory Set
open scoped Topology

noncomputable def threshold (d : ℕ) (σ : ℝ) : ℝ :=
  Real.Gamma (((d : ℝ)+1-σ)/2) / Real.Gamma (((d : ℝ)+1)/2)

/-- The actual initial compression of the Gaussian example is
-lambda + Gamma((n-sigma)/2)/Gamma(n/2). -/
theorem initialCompression {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ) (lam : ℝ) (c : Fin d → ℝ)
    (hdim : σ < (d : ℝ)+1)
    (hρ : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ x = EAS.GaussianData.density x)
    (hu : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ x = EAS.GaussianData.velocity lam c x) :
    EAS.ClassicalInterval.initialCompression hT σ sol.fields = -lam + threshold d σ := by
  have heu : (sol.fields.velocity ⟨0, le_rfl, hT⟩ : OriginSpace d → OriginSpace d) = EAS.GaussianData.velocity lam c := funext hu
  have heρ : (sol.fields.density ⟨0, le_rfl, hT⟩ : OriginSpace d → ℝ) = EAS.GaussianData.density := funext hρ
  have hD := sol.fields.velocity_hasFDerivAt ⟨0, le_rfl, hT⟩ 0
  rw [heu] at hD
  have heD := hD.unique (EAS.GaussianData.velocity_hasFDerivAt_zero lam c)
  dsimp only [EAS.ClassicalInterval.initialCompression, EAS.ClassicalInterval.longitudinal]
  rw [heD, heρ, EAS.GaussianData.convolution_eq_gamma hdim, EAS.GaussianData.diagonal_apply]
  simp [EAS.GaussianData.coefficients, threshold]

/-- The Gaussian family satisfies the compact-interval breakdown bound
with the exact Gamma threshold. Existence is deliberately not assumed
proved here; this is an application to an actual classical solution. -/
theorem time_bound {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.ClassicalInterval.Solution d T hT σ)
    (hr : EAS.ClassicalDensityW11.Regular sol.fields)
    (lam : ℝ) (c : Fin d → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ)+1) (hlam : threshold d σ < lam)
    (hρ : ∀ x, sol.fields.density ⟨0, le_rfl, hT⟩ x = EAS.GaussianData.density x)
    (hu : ∀ x, sol.fields.velocity ⟨0, le_rfl, hT⟩ x = EAS.GaussianData.velocity lam c x) :
    T < 1 / (lam - threshold d σ) := by
  have hcomp := initialCompression sol lam c hdim hρ hu
  have hn : EAS.ClassicalInterval.initialCompression hT σ sol.fields < 0 := by rw [hcomp]; linarith
  have h := EAS.ClassicalBlowup.time_bound sol hr hσ hdim
    (fun x => by rw [hρ]; exact (EAS.GaussianData.density_pos x).le)
    (fun j x => by rw [hρ, hρ]; exact EAS.GaussianData.density_even j x)
    (fun j x => by rw [hu, hu]; exact EAS.GaussianData.velocity_reflection lam c j x)
    (fun j x => by rw [hu]; exact EAS.GaussianData.outward_sign lam c hc j x) hn
  rw [hcomp] at h
  convert h using 1 <;> congr 1 <;> ring

/-- The same explicit bound for a possibly infinite classical endpoint.
The local existence/Sobolev construction remains in D. -/
theorem lifespan_le {d : ℕ} {σ : ℝ} {Tstar : WithTop ℝ}
    (lam : ℝ) (c : Fin d → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hσ : 0 < σ) (hdim : σ < (d : ℝ)+1) (hlam : threshold d σ < lam)
    (hsol : ∀ t : ℝ, ∀ ht : 0 ≤ t, (t : WithTop ℝ) < Tstar →
      ∃ sol : EAS.ClassicalInterval.Solution d t ht σ,
        EAS.ClassicalDensityW11.Regular sol.fields ∧
        (∀ x, sol.fields.density ⟨0, le_rfl, ht⟩ x = EAS.GaussianData.density x) ∧
        (∀ x, sol.fields.velocity ⟨0, le_rfl, ht⟩ x = EAS.GaussianData.velocity lam c x)) :
    Tstar ≤ ((1 / (lam - threshold d σ) : ℝ) : WithTop ℝ) := by
  apply EAS.MaximalLifespan.extended_endpoint_le_of_observation_bound
    (one_div_pos.mpr (sub_pos.mpr hlam)).le
  intro t ht htstar
  obtain ⟨sol, hr, hρ, hu⟩ := hsol t ht htstar
  exact time_bound sol hr lam c hc hσ hdim hlam hρ hu

end EAS.GaussianBlowup

#print axioms EAS.GaussianBlowup.initialCompression
#print axioms EAS.GaussianBlowup.time_bound
#print axioms EAS.GaussianBlowup.lifespan_le
