import EASD.MildShiftAverage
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

theorem velocity_ext {U V : VField n k} (he : U.val.1 = V.val.1) : U = V := by
  apply Subtype.ext
  apply Prod.ext he
  funext i
  have hw := (mem_graph_iff_weak U.val).mp U.property i
  rw [he] at hw
  have hh := hw.ae_eq ((mem_graph_iff_weak V.val).mp V.property i)
  apply Lp.ext
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hh

theorem density_ext {R S : DensitySpace n k} (he : massClass R = massClass S) : R = S := by
  apply Subtype.ext
  refine Prod.ext ?_ (w11_same he)
  apply VectorValued.baseCoordinateCLM_injective
  apply Lp.ext
  have hr := mass_base R
  rw [he] at hr
  change ⇑(R.val.1.val (baseIndex n k)) =ᵐ[domainMeasure n univ] ⇑(S.val.1.val (baseIndex n k))
  have hh : ⇑(R.val.1.val (baseIndex n k)) =ᵐ[volume] ⇑(S.val.1.val (baseIndex n k)) :=
    hr.symm.trans (mass_base S)
  simpa only [domainMeasure,Measure.restrict_univ] using hh

theorem observe_injective (n k : ℕ) : Function.Injective (observe n k) := by
  intro Z W he
  exact Prod.ext (density_ext (congrArg Prod.fst he)) (velocity_ext (congrArg Prod.snd he))

theorem shiftState_zero (Z : StateSpace n k) : shiftState Z 0 = Z := by
  apply observe_injective
  rw [observe_shift]
  exact Prod.ext (shift_zero _) (shift_zero _)

end
end EAS.Mild
#print axioms EAS.Mild.velocity_ext
#print axioms EAS.Mild.density_ext
#print axioms EAS.Mild.observe_injective
#print axioms EAS.Mild.shiftState_zero