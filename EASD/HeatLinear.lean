import EASD.HeatSmoothing
open HeatEquation.WholeSpace MeasureTheory Filter
open scoped ENNReal
namespace EAS.Mild
noncomputable section
local notation "P" => EuclideanSpace ℝ
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

abbrev HeatLp (n : ℕ) (p : ℝ≥0∞) (F : Type*) [NormedAddCommGroup F] :=
  Lp F p (volume : Measure (P (Fin n)))

theorem heat_congr (ht : 0 < t) {f g : P (Fin n) → F} (h : f =ᵐ[volume] g) :
    gaussianFlow t f = gaussianFlow t g := by
  funext x
  rw [gaussianFlow_apply ht, gaussianFlow_apply ht]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

theorem heat_sub (ht : 0 < t) (f g : HeatLp n p F) :
    gaussianFlow t ⇑(f-g) = gaussianFlow t f - gaussianFlow t g := by
  rw [heat_congr ht (Lp.coeFn_sub f g)]
  simp only [gaussianFlow_eq_comp_smul ht]
  have hs := (Real.sqrt_pos.mpr ht).ne'
  exact funext fun x => congrFun (gaussianFlow_one_sub
    (PDE.integrable_polynomialWeight_smul_of_memLp (Fact.out : 1 ≤ p)
      ((Lp.memLp f).comp_smul hs))
    (PDE.integrable_polynomialWeight_smul_of_memLp (Fact.out : 1 ≤ p)
      ((Lp.memLp g).comp_smul hs))) ((Real.sqrt t)⁻¹ • x)

theorem heat_add (ht : 0 < t) (f g : HeatLp n p F) :
    gaussianFlow t ⇑(f+g) = gaussianFlow t f + gaussianFlow t g := by
  have h := heat_sub ht (f+g) g
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

omit [Fact (1 ≤ p)] in
theorem heat_smul (ht : 0 < t) (c : ℝ) (f : HeatLp n p F) :
    gaussianFlow t ⇑(c • f) = c • gaussianFlow t f := by
  rw [heat_congr ht (Lp.coeFn_smul c f)]
  exact gaussianFlow_const_smul t c f

end
end EAS.Mild
#print axioms EAS.Mild.heat_congr
#print axioms EAS.Mild.heat_sub
#print axioms EAS.Mild.heat_add
#print axioms EAS.Mild.heat_smul