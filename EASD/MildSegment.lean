import EASD.MollifiedPair
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)

def slide (ha : 0 ≤ a) (he : a + S ≤ T) (s : Icc (0:ℝ) S) : Icc (0:ℝ) T :=
  ⟨a+s.val,add_nonneg ha s.property.1,(add_le_add_right s.property.2 a).trans he⟩

def segment (ha : 0 ≤ a) (he : a + S ≤ T) (u : Path X T) : Path X S :=
  ⟨fun s => u (slide ha he s),u.continuous.comp
    ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem segment_norm (u : Path X T) : ‖segment ha he u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ => u.norm_coe_le_norm _

theorem Kernel.lag_formula (u : Path X T) (s : Icc (0:ℝ) T) :
    K.duhamel hT u u s = ∫ r in Ioc 0 s.val, K.lag hT u u s.val r := by
  change (∫ r in Ioc 0 T, (Iic s.val).indicator (K.lag hT u u s.val) r) = _
  rw [setIntegral_indicator measurableSet_Iic]
  have hi : Ioc 0 T ∩ Iic s.val = Ioc 0 s.val :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans s.property.2⟩,h.2⟩⟩
  rw [hi]

omit [CompleteSpace X] in
theorem Kernel.lag_on (u : Path X T) (s : Icc (0:ℝ) T) :
    IntegrableOn (K.lag hT u u s.val) (Ioc 0 s.val) := by
  apply ((K.integrand_integrable hT u u s.val).mono_set
    (Ioc_subset_Ioc le_rfl s.property.2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact indicator_of_mem (show r ∈ Iic s.val from hr.2) _

theorem Kernel.segment_split (u : Path X T) (s : Icc (0:ℝ) S) :
    K.duhamel hT u u (slide ha he s) =
      K.duhamel hS (segment ha he u) (segment ha he u) s +
      ∫ r in Ioc s.val (a+s.val), K.lag hT u u (a+s.val) r := by
  have hi := K.lag_on hT u (slide ha he s)
  change IntegrableOn (K.lag hT u u (a+s.val)) (Ioc 0 (a+s.val)) at hi
  have hl : s.val ≤ a+s.val := le_add_of_nonneg_left ha
  rw [K.lag_formula,K.lag_formula]
  change (∫ r in Ioc 0 (a+s.val), K.lag hT u u (a+s.val) r) = _
  rw [← Ioc_union_Ioc_eq_Ioc s.property.1 hl,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc le_rfl hl))
    (hi.mono_set (Ioc_subset_Ioc s.property.1 le_rfl))]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h : s.val-r ∈ Icc 0 S :=
    ⟨sub_nonneg.mpr hr.2,(sub_le_self _ hr.1.le).trans s.property.2⟩
  have hp : projIcc 0 T hT (a+s.val-r) = slide ha he (projIcc 0 S hS (s.val-r)) := by
    rw [projIcc_of_mem hS h,add_sub_assoc]
    exact projIcc_val hT (slide ha he ⟨_,h⟩)
  unfold Kernel.lag
  rw [hp]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.slide
#print axioms EAS.Mild.segment
#print axioms EAS.Mild.segment_norm
#print axioms EAS.Mild.Kernel.lag_formula
#print axioms EAS.Mild.Kernel.lag_on
#print axioms EAS.Mild.Kernel.segment_split