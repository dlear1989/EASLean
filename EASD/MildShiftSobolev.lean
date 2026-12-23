import EASD.MildShiftKernel
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : Pt n)

theorem shift_preserves (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PreservesWeak (F := ℝ) (shiftLp p a).toContinuousLinearMap := by
  intro α f g hw
  refine ⟨((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _,
    ((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _,?_⟩
  intro φ
  have hh := hw.integral_identity (shiftedTest φ (-a))
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ,shift_derivative] at hh ⊢
  change (∫ x, iteratedPartialDeriv α φ.toFun x • shiftLp p a f x) =
    (-1:ℝ)^α.length • ∫ x, φ x • shiftLp p a g x
  rw [shiftLp_pair,shiftLp_pair]
  simp only [sub_eq_add_neg]
  exact hh

def shiftSob (a : Pt n) (U : W^{m,p}(ℝ^n; ℝ)) :=
  sobolevMap m (shift_preserves a p) U

theorem shiftSob_ae (U : W^{m,p}(ℝ^n; ℝ)) (i : DerivIndex n m) :
    ⇑((shiftSob a U).val i) =ᵐ[volume] translate a (U.val i) :=
  (sobolevMap_ae (shift_preserves a p) U i).trans
    ((shift_ae a _).trans (translate_ae a (toVolume_ae (U.val i))))

theorem shiftSob_continuous (hp : p ≠ ∞) (U : W^{m,p}(ℝ^n; ℝ)) :
    Continuous (fun a => shiftSob a U) := by
  apply continuous_induced_rng.mpr
  apply (PiLp.homeomorph p (fun _ : DerivIndex n m => DomainLp n p ℝ)).symm.continuous.comp
    (f := fun a i => (shiftSob a U).val i)
  apply continuous_pi
  intro i
  exact toDomain.continuous.comp (finite_translation hp (toVolume (U.val i)))

end
end EAS.Mild
#print axioms EAS.Mild.shift_preserves
#print axioms EAS.Mild.shiftSob
#print axioms EAS.Mild.shiftSob_ae
#print axioms EAS.Mild.shiftSob_continuous