import EASD.MildWeightedNorm
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



omit [CompleteSpace X] in
theorem damp_cancel' (a : ℝ) (u : Path X T) : damp a (damp (-a) u) = u := by
  simpa only [neg_neg] using damp_cancel (-a) u

theorem Kernel.linear_solve (u f : Path X T) :
    ∃! v, v - K.linearPart hT u v = f := by
  obtain ⟨a,ha,hs⟩ := K.damp_small T ‖u‖
  let L := K.linearPart hT u
  let F := fun w => damp (-a) (f + L (damp a w))
  have hc : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [← damp_sub,add_sub_add_left_eq_sub,← map_sub,← damp_sub]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using K.damp_norm hT u (x-y) ha hs
  let w := ContractingWith.fixedPoint F hc
  have hw : F w = w := hc.fixedPoint_isFixedPt
  refine ⟨damp a w,sub_eq_iff_eq_add.mpr ?_,?_⟩
  · exact (congrArg (damp a) hw.symm).trans (damp_cancel' _ _)
  · intro v hv
    have hh : Function.IsFixedPt F (damp (-a) v) := by
      change damp (-a) (f + K.linearPart hT u (damp a (damp (-a) v))) = _
      rw [damp_cancel',← sub_eq_iff_eq_add.mp hv]
    exact (damp_cancel' a v).symm.trans (congrArg (damp a) (hc.fixedPoint_unique hh))

theorem Kernel.linear_equiv (u : Path X T) :
    ∃ L : Path X T ≃L[ℝ] Path X T, HasFDerivAt (K.residual hT) (L : Path X T →L[ℝ] Path X T) u := by
  let D := ContinuousLinearMap.id ℝ (Path X T) - K.linearPart hT u
  have hb : Function.Bijective D := by
    constructor
    · intro v w h
      exact (K.linear_solve hT u (D w)).unique h rfl
    · intro f
      exact (K.linear_solve hT u f).exists
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2),K.residual_derivative hT u⟩

end
end EAS.Mild
#print axioms EAS.Mild.damp_cancel'
#print axioms EAS.Mild.Kernel.linear_solve
#print axioms EAS.Mild.Kernel.linear_equiv