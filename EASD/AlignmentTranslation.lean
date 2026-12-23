import EASD.HomogeneousSpace
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.QuantitativeCutoff

open MeasureTheory SobolevSpace.Approximation
open scoped ENNReal
namespace EAS.MixedSobolev
noncomputable section

variable {n k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def shiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : Point n) :
    Lp F p (volume : Measure (Point n)) →ₗᵢ[ℝ] Lp F p (volume : Measure (Point n)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+y) (measurePreserving_add_right volume y)

omit [CompleteSpace F] in
theorem shiftLp_pair (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : Point n)
    (u : Lp F p (volume : Measure (Point n))) (f : Point n → ℝ) :
    (∫ x, f x • shiftLp p y u x) = ∫ x, f (x-y) • u x := by
  calc
    _ = ∫ x, f x • u (x+y) := by
      have h : (shiftLp p y u : Point n → F) =ᵐ[volume] fun x => u (x+y) :=
        Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume y)
      apply integral_congr_ae
      filter_upwards [h] with x hx
      rw [hx]
    _ = _ := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (fun x => f (x-y) • u x) y

def shiftGraph (y : Point n) (U : VelocitySpace n k F) : VelocitySpace n k F :=
  ⟨(shiftLp ∞ y U.val.1, fun a => shiftLp 2 y (U.val.2 a)), by
    apply (mem_graph _).mpr
    intro a φ
    let ψ : Test n := TestFunction.mk (fun x => φ.toFun (x-y))
      (φ.contDiff.comp (contDiff_id.sub contDiff_const))
      (φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight y)) (Set.subset_univ _)
    have h := (mem_graph _).mp U.property a ψ
    rw [constraint_apply] at h ⊢
    dsimp only
    rw [shiftLp_pair, shiftLp_pair]
    have he (x : Point n) : ψ x = φ (x-y) := rfl
    simp only [he, ψ, iteratedPartialDeriv_comp_sub] at h
    exact h⟩

theorem shiftGraph_base (y : Point n) (U : VelocitySpace n k F) :
    ‖(shiftGraph y U).val.1‖ = ‖U.val.1‖ := (shiftLp ∞ y).norm_map _

theorem shiftGraph_top (y : Point n) (U : VelocitySpace n k F) (a : Fin k → Fin n) :
    ‖(shiftGraph y U).val.2 a‖ = ‖U.val.2 a‖ := (shiftLp 2 y).norm_map _

end
end EAS.MixedSobolev
#print axioms EAS.MixedSobolev.shiftLp_pair
#print axioms EAS.MixedSobolev.shiftGraph
#print axioms EAS.MixedSobolev.shiftGraph_base
#print axioms EAS.MixedSobolev.shiftGraph_top
