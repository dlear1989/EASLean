import TailMomentum
open MeasureTheory Filter Bornology Set
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} [NeZero n] {σ : ℝ}

theorem momentum_not_L2 {f : Point n → Point n} {P : Point n}
    (h : Tendsto (fun x => ‖x‖ ^ σ • f x) (cobounded _) (𝓝 P))
    (hne : P ≠ 0) (hd : 2*σ ≤ n) : ¬ MemLp f 2 volume := by
  intro hf
  let c := ‖P‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hne)
  obtain ⟨R,_,hb⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (h.norm.eventually (lt_mem_nhds (show c < ‖P‖ from half_lt_self (norm_pos_iff.mpr hne))))
  let r := max 1 R
  let q := -σ + -σ
  let g := (Ioi r).indicator (fun z : ℝ => z ^ q)
  have hg : Integrable (fun x : Point n => g ‖x‖) := by
    apply (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).div_const (c^2)).mono'
    · exact (((measurable_id.pow_const q).indicator measurableSet_Ioi).comp
        measurable_norm).aestronglyMeasurable
    filter_upwards with x
    change ‖g ‖x‖‖ ≤ ‖f x‖^2 / c^2
    unfold g
    by_cases hx : r < ‖x‖
    · have hp : 0 < ‖x‖ := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hx
      have hl : c < ‖‖x‖ ^ σ • f x‖ := hb (show R ≤ ‖x‖ from (le_max_right _ _).trans hx.le)
      rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hl
      rw [indicator_of_mem (show ‖x‖ ∈ Ioi r from hx),Real.norm_of_nonneg
        (Real.rpow_nonneg hp.le _),Real.rpow_add hp,Real.rpow_neg hp.le,← sq,← div_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [le_div_iff₀ hc,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _)]
      exact hl.le
    · rw [indicator_of_notMem (show ‖x‖ ∉ Ioi r from hx),norm_zero]
      positivity
  have hi := (integrable_fun_norm_addHaar (E := Point n) volume (f := g)).mp hg
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : IntegrableOn (fun z : ℝ => z ^ (((n-1 : ℕ):ℝ)+q)) (Ioi r) := by
    apply (hi.mono_set (Ioi_subset_Ioi hr.le)).congr_fun _ measurableSet_Ioi
    intro z hz
    dsimp only
    unfold g
    rw [indicator_of_mem hz,Real.rpow_add (hr.trans hz) (((n-1 : ℕ):ℝ)) q]
    simp [Point,smul_eq_mul]
  have hl := (integrableOn_Ioi_rpow_iff hr).mp hh
  rw [Nat.cast_sub NeZero.one_le,Nat.cast_one] at hl
  unfold q at hl
  linarith

theorem alignment_not_L2 (hs : 0 < σ) (hd : 2*σ ≤ n)
    {ρ : Point n → ℝ} {u : Point n → Point n} (hr : Continuous ρ)
    (hu : Continuous u) (hp : HasCompactSupport u) (hne : (∫ y, ρ y • u y) ≠ 0) :
    ¬ MemLp (physicalAlignment σ ρ u) 2 volume :=
  momentum_not_L2 (alignment_momentum_limit hs hr hu hp) hne hd
end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.alignment_not_L2
