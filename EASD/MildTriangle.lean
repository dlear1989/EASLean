import EASD.MildGenerator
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


omit [CompleteSpace X] in
theorem triangle_swap {f : ℝ → ℝ → X} (hf : Continuous f.uncurry) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, ∫ r in s..t, f r s) =
      ∫ r in (0:ℝ)..t, ∫ s in (0:ℝ)..r, f r s := by
  let g := fun r s : ℝ => if s ≤ r then f r s else 0
  let μ := volume.restrict (Icc 0 t)
  have hi : Integrable g.uncurry (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    have hh : IntegrableOn f.uncurry (Icc 0 t ×ˢ Icc 0 t) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact hh.indicator hm
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  apply Eq.trans _ ((integral_integral_swap hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change (∫ r in s..t, f r s) = ∫ r in Icc 0 t, (Ici s).indicator (fun r => f r s) r
    rw [setIntegral_indicator measurableSet_Ici,intervalIntegral.integral_of_le hs.2,
      ← integral_Icc_eq_integral_Ioc]
    have he : Icc 0 t ∩ Ici s = Icc s t := by
      ext r
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [he]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    change (∫ s in Icc 0 t, (Iic r).indicator (f r) s) = ∫ s in (0:ℝ)..r, f r s
    rw [setIntegral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hr.1,
      ← integral_Icc_eq_integral_Ioc]
    have he : Icc 0 t ∩ Iic r = Icc 0 r := by
      ext s
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hr.2⟩,h.2⟩⟩
    rw [he]

end
end EAS.Mild
#print axioms EAS.Mild.triangle_swap