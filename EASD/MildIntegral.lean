import EASD.MildKernel
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T ε B : ℝ}

namespace Kernel
variable (K : Kernel X ε B) (hT : 0 ≤ T)

def lag (u v : Path X T) (t r : ℝ) :=
  K.op r (u (projIcc 0 T hT (t-r))) (v (projIcc 0 T hT (t-r)))

def integrand (u v : Path X T) (t : ℝ) :=
  (Iic t).indicator (K.lag hT u v t)

theorem lag_continuous (u v : Path X T) (t : ℝ) :
    ContinuousOn (K.lag hT u v t) (Ioc 0 T) := by
  have hc : Continuous (fun r : ℝ => projIcc 0 T hT (t-r)) :=
    continuous_projIcc.comp (continuous_const.sub continuous_id)
  let F := fun r : ℝ => (r,u (projIcc 0 T hT (t-r)),v (projIcc 0 T hT (t-r)))
  have hf : Continuous F := (continuous_id.prodMk
    ((u.continuous.comp hc).prodMk (v.continuous.comp hc)))
  exact K.continuous.comp (f := F) hf.continuousOn
    (fun _ hr => ⟨hr.1,mem_univ _⟩)

theorem integrand_bound (u v : Path X T) (t r : ℝ) (hr : 0 < r) :
    ‖K.integrand hT u v t r‖ ≤ weight ε B r * ‖u‖ * ‖v‖ := by
  have hw := (K.op r).opNorm_nonneg.trans (K.bound r hr)
  unfold integrand
  by_cases h : r ∈ Iic t
  · rw [indicator_of_mem h]
    unfold lag
    exact ((K.op r).le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul (K.bound r hr) (u.norm_coe_le_norm _) (norm_nonneg _) hw)
        (v.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg hw (norm_nonneg _)))
  · rw [indicator_of_notMem h,norm_zero]
    positivity

theorem integrand_integrable (u v : Path X T) (t : ℝ) :
    IntegrableOn (K.integrand hT u v t) (Ioc 0 T) := by
  apply (((weight_integrable T K.viscosity B).mul_const ‖u‖).mul_const ‖v‖).mono'
  · exact ((K.lag_continuous hT u v t).aestronglyMeasurable measurableSet_Ioc).indicator
      measurableSet_Iic
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact K.integrand_bound hT u v t r hr.1

theorem integral_continuous [CompleteSpace X] (u v : Path X T) :
    Continuous (fun t => ∫ r in Ioc 0 T, K.integrand hT u v t r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun r => weight ε B r * ‖u‖ * ‖v‖)
    (Eventually.of_forall (fun s => (K.integrand_integrable hT u v s).aestronglyMeasurable))
  · apply Eventually.of_forall
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact K.integrand_bound hT u v s r hr.1
  · exact ((weight_integrable T K.viscosity B).mul_const ‖u‖).mul_const ‖v‖
  · filter_upwards [Measure.ae_ne (volume.restrict (Ioc 0 T)) t] with r hr
    rcases lt_or_gt_of_ne hr with h|h
    · have hp : Continuous (fun s : ℝ => projIcc 0 T hT (s-r)) :=
        continuous_projIcc.comp (continuous_id.sub continuous_const)
      have hh : Continuous (fun s => K.lag hT u v s r) :=
        ((K.op r).continuous.comp (u.continuous.comp hp)).clm_apply (v.continuous.comp hp)
      apply hh.continuousAt.congr
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (indicator_of_mem (show r ∈ Iic s from (show r < s from hs).le) _).symm
    · apply (continuousAt_const (y := (0 : X))).congr
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (indicator_of_notMem (show r ∉ Iic s from (show s < r from hs).not_ge) _).symm
end Kernel

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.lag_continuous
#print axioms EAS.Mild.Kernel.integrand_bound
#print axioms EAS.Mild.Kernel.integrand_integrable
#print axioms EAS.Mild.Kernel.integral_continuous