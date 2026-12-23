import EASD.MildUniformTime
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






def gradientMap : DensitySpace n k →L[ℝ] Grad n :=
  ∑ j : Fin n, ((injectAxis j).compLpL 1 volume).comp
    ((wholeSpaceRowCLM 1).comp ((VectorValued.coordinateCLM (singleDerivIndex n j)).comp
      densityW11CLM))

theorem gradientMap_apply (R : DensitySpace n k) : gradientMap R = gradientClass R := by
  unfold gradientMap
  rw [sum_apply]
  rfl

variable {T : ℝ} (hT : 0 ≤ T) (u : Path (StateSpace n k) T)

def curve (hT : 0 ≤ T) (u : Path (StateSpace n k) T) (s : ℝ) :=
  u (projIcc 0 T hT s)

theorem curve_continuous : Continuous (curve hT u) :=
  u.continuous.comp continuous_projIcc

theorem curve_apply (s : Icc (0:ℝ) T) : curve hT u s.val = u s := by
  unfold curve
  rw [projIcc_val]

theorem curve_components :
    Continuous (fun t => (curve hT u t).2) ∧
    Continuous (fun t => densityHGraphCLM (curve hT u t).1) ∧
    Continuous (fun t => massClass (curve hT u t).1) ∧
    Continuous (fun t => gradientClass (curve hT u t).1) := by
  have hc := curve_continuous hT u
  refine ⟨hc.snd,densityHGraphCLM.continuous.comp hc.fst,
    massMap.continuous.comp hc.fst,?_⟩
  simp_rw [← gradientMap_apply]
  exact gradientMap.continuous.comp hc.fst

theorem lower_density_of_observe {Z : StateSpace n k} {W : StateSpace n m}
    (hkm : k ≤ m) (he : observe n k Z = observe n m W) :
    lowerOrderCLM hkm (densityHGraphCLM W.1) = densityHGraphCLM Z.1 := by
  have hh : massClass Z.1 = massClass W.1 := congrArg Prod.fst he
  have hb := mass_base Z.1
  rw [hh] at hb
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  apply Lp.ext
  change baseRepresentative (lowerOrderCLM hkm (densityHGraphCLM W.1)) =ᵐ[domainMeasure n univ]
    baseRepresentative (densityHGraphCLM Z.1)
  rw [baseRepresentative_lowerOrderCLM]
  simpa only [domainMeasure,Measure.restrict_univ] using (mass_base W.1).symm.trans hb

end
end EAS.Mild
#print axioms EAS.Mild.gradientMap
#print axioms EAS.Mild.gradientMap_apply
#print axioms EAS.Mild.curve
#print axioms EAS.Mild.curve_continuous
#print axioms EAS.Mild.curve_apply
#print axioms EAS.Mild.curve_components
#print axioms EAS.Mild.lower_density_of_observe