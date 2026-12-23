import EAS.ClassicalContinuityWeak

namespace EAS.ClassicalDensitySource

open MeasureTheory Set
open scoped NNReal ContDiff BoundedContinuousFunction

noncomputable def source {d : ℕ}
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (p : ℝ × OriginSpace d) : ℝ :=
  -(Dρ p.1 p.2 (u p.1 p.2)) - ρ p.1 p.2 *
    ∑ j : Fin (d + 1), (Du p.1 p.2 (EuclideanSpace.single j 1)) j

/-- Joint evaluation is continuous in the bounded continuous norm. -/
theorem eval_continuousOn {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} (f : ℝ → (OriginSpace d →ᵇ F)) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × OriginSpace d => f p.1 p.2)
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  have he : Continuous (fun q : (OriginSpace d →ᵇ F) × OriginSpace d => q.1 q.2) := continuous_eval
  have hp : ContinuousOn (fun p : ℝ × OriginSpace d => (f p.1, p.2))
      ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) :=
    (hf.comp (s := (Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) continuous_fst.continuousOn (fun _ hp => hp.1)).prodMk continuous_snd.continuousOn
  exact he.comp_continuousOn hp

/-- The classical density source is jointly continuous on the time
cylinder, as a consequence of the actual C_b^1 temporal topology. -/
theorem continuousOn_source {d : ℕ} {T : ℝ}
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (hρ : ContinuousOn ρ (Icc 0 T)) (hDρ : ContinuousOn Dρ (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hDu : ContinuousOn Du (Icc 0 T)) :
    ContinuousOn (source ρ Dρ u Du) ((Icc 0 T) ×ˢ (univ : Set (OriginSpace d))) := by
  have hDρe := eval_continuousOn Dρ hDρ
  have hDue := eval_continuousOn Du hDu
  apply (hDρe.clm_apply (eval_continuousOn u hu)).neg.sub
  apply (eval_continuousOn ρ hρ).mul
  apply continuousOn_finsetSum
  intro j _
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
    (hDue.clm_apply continuousOn_const)

/-- Expansion of div(ρu), derived from the genuine spatial derivatives. -/
theorem divergence_eq {d : ℕ}
    (ρ : OriginSpace d → ℝ) (Dρ : OriginSpace d → OriginSpace d →L[ℝ] ℝ)
    (u : OriginSpace d → OriginSpace d)
    (Du : OriginSpace d → OriginSpace d →L[ℝ] OriginSpace d)
    (hρ : ∀ y, HasFDerivAt ρ (Dρ y) y) (hu : ∀ y, HasFDerivAt u (Du y) y)
    (y : OriginSpace d) :
    (∑ j : Fin (d + 1), fderiv ℝ (fun z => ρ z * (u z) j) y (EuclideanSpace.single j 1)) =
      Dρ y (u y) + ρ y * ∑ j : Fin (d + 1), (Du y (EuclideanSpace.single j 1)) j := by
  have hcoord (j : Fin (d + 1)) :
      HasFDerivAt (fun z => (u z) j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (Du y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y (hu y)
  have hprod (j : Fin (d + 1)) :
      fderiv ℝ (fun z => ρ z * (u z) j) y (EuclideanSpace.single j 1) =
        Dρ y (EuclideanSpace.single j 1) * (u y) j +
          ρ y * (Du y (EuclideanSpace.single j 1)) j := by
    have hp := (hρ y).mul (hcoord j)
    change HasFDerivAt (fun z => ρ z * (u z) j) _ y at hp
    rw [hp.fderiv]
    simp only [add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  simp_rw [hprod]
  rw [Finset.sum_add_distrib, Finset.mul_sum,
    EAS.ClassicalContinuitySpatial.linear_apply_eq_sum]

end EAS.ClassicalDensitySource

#print axioms EAS.ClassicalDensitySource.continuousOn_source
#print axioms EAS.ClassicalDensitySource.divergence_eq
