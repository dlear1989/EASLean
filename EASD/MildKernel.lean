import EASD.ExactInitialTime
import EASD.HeatTimeFactor
import Mathlib.Topology.MetricSpace.Contracting
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T ε B : ℝ}

def weight (ε B r : ℝ) := B * (1 + (ε * r) ^ (-(1/2 : ℝ)))

theorem weight_integrable (T : ℝ) (hε : 0 < ε) (B : ℝ) :
    IntegrableOn (weight ε B) (Ioc 0 T) := by
  have hh : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2:ℝ))) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 T) := integrableOn_const
    (by simp)
  have hi := (hc.add (hh.1.const_mul (ε ^ (-(1/2:ℝ))))).const_mul B
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [weight,Pi.add_apply,Real.mul_rpow hε.le hr.1.le]

theorem weight_integral (hT : 0 ≤ T) (hε : 0 < ε) (B : ℝ) :
    (∫ r in Ioc 0 T, weight ε B r) = B * (T + 2 * Real.sqrt (T/ε)) := by
  have hh := HeatTimeFactor.integral hT hε
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => (ε*r)^(-(1/2 : ℝ))) T] at hh
  simp only [sub_self,sub_zero,intervalIntegral.integral_of_le hT] at hh
  have hi : IntegrableOn (fun r : ℝ => (ε*r)^(-(1/2:ℝ))) (Ioc 0 T) := by
    have hc : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2:ℝ))) volume 0 T :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply (hc.1.const_mul (ε ^ (-(1/2:ℝ)))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (Real.mul_rpow hε.le hr.1.le).symm
  unfold weight
  rw [integral_const_mul,integral_add (integrableOn_const (by simp)) hi,hh]
  simp [Real.volume_real_Ioc_of_le hT]

abbrev Path (X : Type*) [TopologicalSpace X] (T : ℝ) := C(Icc (0:ℝ) T, X)

/-- Lag-dependent bilinear kernel after heat propagation. Only joint
continuity for positive lags and the one-derivative heat bound are used. -/
structure Kernel (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (ε B : ℝ) where
  op : ℝ → X →L[ℝ] X →L[ℝ] X
  continuous : ContinuousOn (fun p : ℝ × X × X => op p.1 p.2.1 p.2.2)
    (Ioi 0 ×ˢ univ)
  bound : ∀ r, 0 < r → ‖op r‖ ≤ weight ε B r
  viscosity : 0 < ε
  coefficient : 0 ≤ B

end
end EAS.Mild
#print axioms EAS.Mild.weight_integrable
#print axioms EAS.Mild.weight_integral