import EASD.VelocityManuscript
import EASD.DensityRateContinuity
import EASD.PhysicalDensityW11Norms
import EASD.ViscousAntitone
import EASD.ViscousMassMaximum
open MeasureTheory Set
open scoped ENNReal Topology
namespace EAS.UniformTime
noncomputable section

/-- The upper envelope, rather than X itself, is differentiated. -/
theorem quadratic_time {T C A : ℝ} {X : ℝ → ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hc : ContinuousOn X (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ X t)
    (hb : ∀ t ∈ Icc 0 T, X t ≤ A + C * ∫ s in (0:ℝ)..t, (X s)^2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hs : 2*C*A*t ≤ 1) : X t ≤ 2*A := by
  let f := fun s => (X s)^2
  let Y := fun s => A + C * ∫ r in (0:ℝ)..s, f r
  have hT := ht.1.trans ht.2
  have hf : ContinuousOn f (Icc 0 T) := hc.pow 2
  have hi : IntegrableOn f (uIcc 0 T) volume := by rw [uIcc_of_le hT]; exact hf.integrableOn_Icc
  have hy : ContinuousOn Y (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval hi
    rw [uIcc_of_le hT] at hh
    exact continuousOn_const.add (continuousOn_const.mul hh)
  have hp (s : ℝ) (h : s ∈ Icc 0 T) : 0 < Y s :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg hC
      (intervalIntegral.integral_nonneg h.1 (fun _ _ => sq_nonneg _)))
  have hd (s : ℝ) (h : s ∈ Ioo 0 T) : HasDerivAt Y (C * f s) s := by
    have hi' : IntervalIntegrable f volume 0 s := (hf.mono (Icc_subset_Icc_right h.2.le)).intervalIntegrable_of_Icc h.1.le
    have hm := hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc s
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds h.1 h.2)] at hm
    exact ((intervalIntegral.integral_hasDerivAt_right hi' hm
      (hf.continuousAt (Icc_mem_nhds h.1 h.2))).const_mul C).const_add A
  let Z := fun s => (Y s)⁻¹ + C * s
  have hZ : ContinuousOn Z (Icc 0 T) :=
    (hy.inv₀ (fun s h => (hp s h).ne')).add (continuousOn_const.mul continuousOn_id)
  have hdz (s : ℝ) (h : s ∈ interior (Icc 0 T)) :
      HasDerivAt Z (-(C * f s) / (Y s)^2 + C * 1) s := by
    rw [interior_Icc] at h
    exact ((hd s h).inv (hp s (Ioo_subset_Icc_self h)).ne').add
      ((hasDerivAt_id' s).const_mul C)
  have hz : MonotoneOn Z (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hZ
      (fun s h => (hdz s h).differentiableAt.differentiableWithinAt)
    intro s h
    rw [(hdz s h).deriv, mul_one,neg_div,neg_add_eq_sub,sub_nonneg]
    have h' := interior_subset h
    apply (div_le_iff₀ (sq_pos_of_pos (hp s h'))).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn s h') (hb s h') 2) hC
  have he := hz (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  have h0 : Y 0 = A := by simp [Y]
  change (Y 0)⁻¹ + C * 0 ≤ (Y t)⁻¹ + C * t at he
  rw [h0,mul_zero,add_zero] at he
  have hu : (2*A)⁻¹ ≤ (Y t)⁻¹ := by
    have : C*t ≤ (2*A)⁻¹ := by rw [← one_div,le_div_iff₀ (by positivity)]; nlinarith
    have eq : A⁻¹ = 2 * (2*A)⁻¹ := by field_simp
    linarith
  exact (hb t ht).trans ((inv_le_inv₀ (by positivity) (hp t ht)).mp hu)

end
end EAS.UniformTime
#print axioms EAS.UniformTime.quadratic_time
