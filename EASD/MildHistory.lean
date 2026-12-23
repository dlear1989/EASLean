import EASD.MildGlue
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)


def Kernel.history (hT : 0 ≤ T) (hS : 0 ≤ S) (ha : 0 ≤ a) (he : a + S ≤ T)
    (u : Path X T) : Path X S :=
  K.residual hS (segment ha he u) - segment ha he (K.residual hT u)

theorem Kernel.history_apply (u : Path X T) (s : Icc (0:ℝ) S) :
    K.history hT hS ha he u s =
      ∫ r in Ioc s.val (a+s.val), K.lag hT u u (a+s.val) r := by
  change K.residual hS _ s - K.residual hT u (slide ha he s) = _
  rw [K.residual_segment hT hS ha he (K.solves_residual hT u)]
  abel

theorem Kernel.history_zero (u : Path X T) :
    K.history hT hS ha he u ⟨0,le_rfl,hS⟩ =
      K.duhamel hT u u (slide ha he ⟨0,le_rfl,hS⟩) := by
  rw [K.history_apply,K.lag_formula]
  rfl

theorem Kernel.history_congr {u v : Path X T}
    (hp : ∀ t : Icc (0:ℝ) T, t.val ≤ a → u t = v t) :
    K.history hT hS ha he u = K.history hT hS ha he v := by
  ext s
  rw [K.history_apply,K.history_apply]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h : a+s.val-r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hr.2,(sub_le_self _ (s.property.1.trans hr.1.le)).trans
      (slide ha he s).property.2⟩
  have ht : (projIcc 0 T hT (a+s.val-r)).val ≤ a := by
    rw [projIcc_of_mem hT h]
    exact sub_le_iff_le_add.mpr (by gcongr; exact hr.1.le)
  unfold Kernel.lag
  rw [hp _ ht]

theorem Kernel.history_bound (u : Path X T) :
    ‖K.history hT hS ha he u‖ ≤ B * (T + 2 * Real.sqrt (T/ε)) * ‖u‖ * ‖u‖ := by
  have hb := K.coefficient
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  rw [K.history_apply]
  have hi : IntegrableOn (fun r => weight ε B r * ‖u‖ * ‖u‖) (Ioc 0 T) := ((weight_integrable T K.viscosity B).mul_const ‖u‖).mul_const ‖u‖
  have hsub : Ioc s.val (a+s.val) ⊆ Ioc 0 T :=
    Ioc_subset_Ioc s.property.1 (slide ha he s).property.2
  apply (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_).trans
  · have hh := setIntegral_mono_set hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hw := (K.op r).opNorm_nonneg.trans (K.bound r hr.1)
      positivity) (Filter.Eventually.of_forall hsub)
    exact hh.trans (by rw [integral_mul_const,integral_mul_const,weight_integral hT K.viscosity B])
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hh := K.integrand_bound hT u u (a+s.val) r (hsub hr).1
    rwa [Kernel.integrand,indicator_of_mem (show r ∈ Iic (a+s.val) from hr.2)] at hh

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.history
#print axioms EAS.Mild.Kernel.history_apply
#print axioms EAS.Mild.Kernel.history_zero
#print axioms EAS.Mild.Kernel.history_congr
#print axioms EAS.Mild.Kernel.history_bound