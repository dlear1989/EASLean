import BasePointwise
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ}
local notation "X" => EAS.MixedSobolev.Point n

theorem path_of_majorant {T : ℝ} (v : ℝ → X → X) (hv : Continuous v.uncurry)
    {G : X → ℝ} (hi : Integrable G)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖^2 ≤ G x) :
    ∃ U : C(Icc (0:ℝ) T, Lp X 2 (volume : Measure X)), ∀ s, ⇑(U s) =ᵐ[volume] v s := by
  have hm (s : Icc (0:ℝ) T) : MemLp (v s) 2 volume := by
    have hc : Continuous (v s) := hv.comp (continuous_const.prodMk continuous_id)
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    apply hi.mono' (hc.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖‖v s x‖^2‖ ≤ G x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb s s.property x
  let U := fun s => (hm s).toLp (v s)
  have he (s) : ⇑(U s) =ᵐ[volume] v s := (hm s).coeFn_toLp
  refine ⟨⟨U,continuous_iff_continuousAt.mpr fun s => ?_⟩,he⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have eq (t) : ‖U t - U s‖^2 = ∫ x, ‖v t x - v s x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U t) (U s),he t,he s] with x h h1 h2
    rw [h,Pi.sub_apply,h1,h2,real_inner_self_eq_norm_sq]
  have hl : Tendsto (fun t : Icc (0:ℝ) T => ∫ x, ‖v t x - v s x‖^2) (𝓝 s)
      (𝓝 (∫ _ : X, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4 * G x)
      _ _ (hi.const_mul 4)
    · filter_upwards with x
      have h : Continuous (fun t : Icc (0:ℝ) T => v t x) :=
        hv.comp (continuous_subtype_val.prodMk continuous_const)
      simpa [Pi.pow_def] using (((h.sub (continuous_const (y := v s x))).norm.pow 2).tendsto s)
    · filter_upwards with t
      have hc (z : ℝ) : Continuous (v z) := hv.comp (continuous_const.prodMk continuous_id)
      exact (((hc t).sub (hc s)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with x
      change ‖‖v t x - v s x‖^2‖ ≤ 4 * G x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v t x) (v s x)) 2
      nlinarith [hb t t.property x,hb s s.property x,sq_nonneg (‖v t x‖ - ‖v s x‖)]
  simp only [← eq,integral_zero] at hl
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

set_option maxHeartbeats 1400000 in
theorem source_energy {T : ℝ} {a : ℝ → X → X} (ha : Continuous a.uncurry)
    {M : ℝ≥0∞} (hm : M < ⊤) (hb : ∀ t ∈ Icc 0 T, eLpNorm (a t) 2 volume ≤ M) :
    Integrable (fun x => ∫ s in Ioc 0 T, ‖a s x‖^2) volume := by
  let μ := volume.restrict (Ioc 0 T)
  let F := fun p : ℝ × X => ‖a p.1 p.2‖^2
  have hi : Integrable F (μ.prod volume) := by
    have hmF : Continuous F := by simpa [F,Pi.pow_def,Function.uncurry] using ha.norm.pow 2
    apply (integrable_prod_iff hmF.aestronglyMeasurable).mpr
    have h (s) (j : s ∈ Ioc 0 T) : MemLp (a s) 2 volume :=
      lt_of_le_of_lt (hb s (Ioc_subset_Icc_self j)) hm
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s j
      exact (memLp_two_iff_integrable_sq_norm (h s j).aestronglyMeasurable).mp (h s j)
    · apply (integrableOn_const (s:=Ioc 0 T) (C:=M.toReal^2)
        (by simp : volume (Ioc 0 T) ≠ ∞)).mono'
      · exact hmF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s j
      change ‖(∫ y, ‖‖a s y‖^2‖)‖ ≤ M.toReal^2
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
        (h s j).norm.integral_sq_eq_lpNorm_sq,lpNorm,
        eLpNorm_norm _ (h s j).aestronglyMeasurable]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono hm.ne (hb s (Ioc_subset_Icc_self j))) 2
  exact hi.integral_prod_right
end
end EAS.Mild
#print axioms EAS.Mild.path_of_majorant
#print axioms EAS.Mild.source_energy
