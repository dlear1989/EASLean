import GeneralVector
import BridgeMy
open MeasureTheory SobolevSpace EAS.MixedSobolev
open scoped ENNReal SchwartzMap Sobolev
namespace EAS.HomogeneousEmbedding
noncomputable section

/-- Positive orders for real velocity data and arbitrary complex cutoffs. -/
theorem real_velocity_fourier {n m : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * (((m + 1 : ℕ) : ℝ) - 1))
    (χ : Point n → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) χ) (hp : HasCompactSupport χ)
    (hone : ∀ᶠ ξ in nhds (0 : Point n), χ ξ = 1) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Fin n → VelocitySpace n (m+1) ℝ,
      ∃ g : Fin n → Fin n → Lp ℝ ∞ (volume : Measure (Point n)),
        (∀ l i, VectorValued.HasWeakDerivativeOn ⊤ [i] (U l).val.1 (g i l)) ∧
        ∀ a : List (Fin n), a.length = r+1 → ∀ x,
          ‖fun l => PDE.iteratedPartialDeriv a (lowC (hp.toSchwartzMap hs)
            (Complex.ofRealCLM.compLp (U l).val.1)) x‖ ≤ C * ‖g‖ := by
  obtain ⟨B,hB,h⟩ := (vector_frequency_decomposition (m+1) χ hs hp hone).2.2 r
  refine ⟨B * n, by positivity, fun U => ?_⟩
  choose v hv using fun l => ReviewM2.velocity_gradient_weak hk (U l)
  let g := fun i l => v l i
  let gc := fun i l => Complex.ofRealCLM.compLp (g i l)
  refine ⟨g,hv,fun a ha x => ?_⟩
  have hb (i : Fin n) : ‖gc i‖ ≤ ‖g‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro l
    have hc : ‖gc i l‖ ≤ ‖g i l‖ := by
      simpa [gc] using Complex.ofRealCLM.norm_compLp_le (g i l)
    exact hc.trans ((norm_le_pi_norm (g i) l).trans (norm_le_pi_norm g i))
  refine (h (fun l => Complex.ofRealCLM.compLp (U l).val.1) gc
    (fun l i => mapped_weak_derivative Complex.ofRealCLM _ _ [i] (hv l i)) a ha x).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.real_velocity_fourier
