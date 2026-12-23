import EASD.CommonComparison
import PDE.FDeriv.PartialDeriv.Energy
import PDE.Spaces.Sobolev.Approximation.VectorValued.ClassicalDerivatives
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n : ℕ}

theorem column_bound (V : W^{2,∞}(ℝ^n; Pt n)) (u : Pt n → Pt n)
    (hu : ContDiff ℝ 2 u)
    (hb : (V.val (baseIndex n 2) : Pt n → Pt n) =ᵐ[volume] u)
    (a : List (Fin n)) (ha : a.length ≤ 2) (x : Pt n) :
    ‖iteratedPartialDeriv a u x‖ ≤ ‖V‖ := by
  let i := derivIndexOfList a ha
  have hb' : (V.val (baseIndex n 2) : Pt n → Pt n) =ᵐ[domainMeasure n (⊤ : TopologicalSpace.Opens (Pt n))] u := by
    simpa only [domainMeasure, TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hb
  have hw := (V.property.hasWeakDerivativeOn_list a ha).congr_ae hb' Filter.EventuallyEq.rfl
  have hc : VectorValued.HasWeakDerivativeOn ⊤ a u (iteratedPartialDeriv a u) :=
    VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiff hu a ha
  have he : (V.val i : Pt n → Pt n) =ᵐ[volume] iteratedPartialDeriv a u := by
    simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hw.ae_eq hc
  have hl : ∀ᵐ y ∂domainMeasure n (⊤ : TopologicalSpace.Opens (Pt n)), ‖V.val i y‖ ≤ ‖V.val i‖ := by
    have hh : ∀ᵐ y ∂domainMeasure n (⊤ : TopologicalSpace.Opens (Pt n)), ‖V.val i y‖ₑ ≤ eLpNorm (V.val i) ∞ (domainMeasure n (⊤ : TopologicalSpace.Opens (Pt n))) := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (V.val i))]
      exact ae_le_eLpNormEssSup
    filter_upwards [hh] with y hy
    simpa only [toReal_eNorm,Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top (V.val i)) hy
  have hl' : ∀ᵐ y ∂volume, ‖V.val i y‖ ≤ ‖V.val i‖ := by
    simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hl
  have hmax : (fun y => max ‖iteratedPartialDeriv a u y‖ ‖V‖) =ᵐ[volume] fun _ => ‖V‖ := by
    filter_upwards [he,hl'] with y hy hz
    rw [← hy]
    exact max_eq_right (hz.trans (VectorValued.norm_coordinate_le i V))
  have hcont := (contDiff_iteratedPartialDeriv_of_le hu a ha).continuous
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq hmax
    (hcont.norm.max continuous_const) continuous_const) x)

end
end EAS.UniformTime
#print axioms EAS.UniformTime.column_bound
