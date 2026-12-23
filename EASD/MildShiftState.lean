import EASD.MildShiftSobolev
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

def shiftDensity (a : Pt n) (R : DensitySpace n k) : DensitySpace n k :=
  ⟨(shiftSob a R.val.1,shiftSob a R.val.2),by
    apply (mem_densityGraph_iff_ae _).mpr
    have hh := (mem_densityGraph_iff_ae R.val).mp R.property
    simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hh ⊢
    exact (shiftSob_ae a R.val.1 (baseIndex n k)).trans
      ((translate_ae a hh).trans (shiftSob_ae a R.val.2 (baseIndex n 1)).symm)⟩

def shiftState (Z : StateSpace n k) (a : Pt n) : StateSpace n k :=
  (shiftDensity a Z.1,shiftGraph a Z.2)

theorem shiftMass (a : Pt n) (R : DensitySpace n k) :
    massClass (shiftDensity a R) = shiftLp 1 a (massClass R) := by
  apply Lp.ext
  exact (massClass_ae _).trans ((shiftSob_ae a R.val.2 (baseIndex n 1)).trans
    ((translate_ae a (massClass_ae R).symm).trans (shift_ae a _).symm))

theorem observe_shift (Z : StateSpace n k) (a : Pt n) :
    observe n k (shiftState Z a) = shiftBase a (observe n k Z) :=
  Prod.ext (shiftMass a Z.1) rfl

theorem shiftDensity_continuous (R : DensitySpace n k) :
    Continuous (fun a => shiftDensity a R) :=
  ((shiftSob_continuous (by norm_num) R.val.1).prodMk
    (shiftSob_continuous (by norm_num) R.val.2)).subtype_mk _

theorem shiftState_continuous [NeZero n] (hk : (n : ℝ) < 2 * k) (Z : StateSpace n k) :
    Continuous (shiftState Z) := by
  apply Continuous.prodMk (shiftDensity_continuous Z.1)
  obtain ⟨u,hc,_,he⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) Z.2
  apply Continuous.subtype_mk
  apply Continuous.prodMk (uniform_translation _ u hc he)
  exact continuous_pi fun i => finite_translation (by norm_num) (Z.2.val.2 i)

end
end EAS.Mild
#print axioms EAS.Mild.shiftDensity
#print axioms EAS.Mild.shiftState
#print axioms EAS.Mild.shiftMass
#print axioms EAS.Mild.observe_shift
#print axioms EAS.Mild.shiftDensity_continuous
#print axioms EAS.Mild.shiftState_continuous