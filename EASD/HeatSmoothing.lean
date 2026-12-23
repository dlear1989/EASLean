import PDE.Parabolic.Heat.WholeSpace.GaussianFlow

open MeasureTheory
open HeatEquation.WholeSpace
open scoped ENNReal

namespace EAS.HeatEstimates

/-- The actual whole-space heat convolution gains one derivative, with the
viscous factor (νt)^(-1/2), also at the endpoint exponents 1 and infinity. -/
theorem one_derivative {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν t : ℝ}, 0 < ν → 0 < t →
      ∀ {f : EuclideanSpace ℝ (Fin n) → F}, MemLp f p volume →
        (eLpNorm (iteratedFDeriv ℝ 1 (gaussianFlow (ν * t) f)) p volume).toReal ≤
          C * (ν * t) ^ (-(1 / 2 : ℝ)) * (eLpNorm f p volume).toReal := by
  obtain ⟨C, hC, hbound⟩ := eLpNorm_iteratedFDeriv_gaussianFlow_le
    (n := n) (E := F) 1 hp (le_refl p)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ν t hν ht f hf
  have hb := hbound (mul_pos hν ht) hf
  simp only [sub_self, mul_zero, sub_zero, Nat.cast_one] at hb
  have hfinite : C * ENNReal.ofReal ((ν * t) ^ (-(1 / 2 : ℝ))) *
      eLpNorm f p volume ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.ofReal_lt_top) hf).ne
  have h := ENNReal.toReal_mono hfinite hb
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_pos hν ht).le _)] using h

end EAS.HeatEstimates

#print axioms EAS.HeatEstimates.one_derivative
