import EASD.MildSegment
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)


def Kernel.residual (hT : 0 ≤ T) (u : Path X T) := u - K.duhamel hT u u

theorem Kernel.solves_residual (u : Path X T) : K.Solves hT (K.residual hT u) u :=
  (K.solves_iff hT _ _).mpr (sub_add_cancel _ _)

theorem Kernel.residual_bound {M : ℝ} (hm : 0 ≤ M) {u : Path X T} (hu : ‖u‖ ≤ M)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * (4*M) ≤ 1/4) :
    ‖K.residual hT u‖ ≤ 4*M/2 := by
  have hb := K.coefficient
  apply (norm_sub_le _ _).trans
  apply (add_le_add hu (K.duhamel_norm hT u u)).trans
  calc
    _ ≤ M + B * (T + 2 * Real.sqrt (T/ε)) * M * M := by gcongr
    _ ≤ _ := by linarith only [hm,mul_le_mul_of_nonneg_right hs hm]

theorem Kernel.residual_segment {f u : Path X T} (hu : K.Solves hT f u)
    (s : Icc (0:ℝ) S) :
    K.residual hS (segment ha he u) s = f (slide ha he s) +
      ∫ r in Ioc s.val (a+s.val), K.lag hT u u (a+s.val) r := by
  have hh := congrArg (fun w : Path X T => w (slide ha he s))
    ((K.solves_iff hT _ _).mp hu)
  change f _ + K.duhamel hT u u (slide ha he s) = u (slide ha he s) at hh
  change u (slide ha he s) - K.duhamel hS _ _ s = _
  rw [← hh,K.segment_split hT hS ha he]
  abel

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {C : ℝ} (L : Kernel Y ε C) (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z)

theorem residual_related (hc : Compatible K L P Q) {f u : Path X T} {g v : Path Y T}
    (hf : Related P Q f g) (hu : K.Solves hT f u) (hv : L.Solves hT g v)
    (hp : ∀ t : Icc (0:ℝ) T, t.val ≤ a → P (u t) = Q (v t)) :
    Related P Q (K.residual hS (segment ha he u)) (L.residual hS (segment ha he v)) := by
  intro s
  rw [K.residual_segment hT hS ha he hu,L.residual_segment hT hS ha he hv,
    map_add,map_add,hf]
  congr 1
  have hi : IntegrableOn (K.lag hT u u (a+s.val)) (Ioc s.val (a+s.val)) :=
    (K.lag_on hT u (slide ha he s)).mono_set (Ioc_subset_Ioc s.property.1 le_rfl)
  have hj : IntegrableOn (L.lag hT v v (a+s.val)) (Ioc s.val (a+s.val)) :=
    (L.lag_on hT v (slide ha he s)).mono_set (Ioc_subset_Ioc s.property.1 le_rfl)
  rw [← P.integral_comp_comm hi,← Q.integral_comp_comm hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply hc r (s.property.1.trans_lt hr.1)
  apply hp
  have h : a+s.val-r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hr.2,(sub_le_self _ (s.property.1.trans hr.1.le)).trans
      (slide ha he s).property.2⟩
  rw [projIcc_of_mem hT h]
  exact sub_le_iff_le_add.mpr (by gcongr; exact hr.1.le)

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.residual
#print axioms EAS.Mild.Kernel.solves_residual
#print axioms EAS.Mild.Kernel.residual_bound
#print axioms EAS.Mild.Kernel.residual_segment
#print axioms EAS.Mild.residual_related