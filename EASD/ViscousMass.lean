import EASD.ViscousMassError
open SobolevSpace.Approximation
open MeasureTheory EAS.HomogeneousEmbedding
open Set Metric PDE
open Filter Topology
open scoped Laplacian InnerProductSpace
namespace EAS.Viscous
noncomputable section
variable {n : ℕ} {T : ℝ}

/-- Conservation from the scalar PDE on the open slab. A finite uniform
L¹ bound suffices, without differentiating at either endpoint. -/
theorem mass_conserved {ε M N : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {ρ : ℝ → Point n → ℝ} {u : ℝ → Point n → Point n}
    (hc : ContinuousOn ρ.uncurry (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × Point n =>
      densityScalarEvolution ε (ρ p.1) (u p.1) (PDE.divergence (u p.1)) p.2)
      (Ioo 0 T ×ˢ univ))
    (hi : ∀ t ∈ Icc 0 T, Integrable (ρ t))
    (hn : ∀ t ∈ Ioo 0 T, (∫ x, ρ t x) ≤ N)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ ρ t x)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ M)
    (hf : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (ρ t))
    (hu : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (u t))
    (htime : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ρ s x)
      (densityScalarEvolution ε (ρ t) (u t) (PDE.divergence (u t)) x) t) :
    ∀ a ∈ Icc 0 T, (∫ x, ρ a x) = ∫ x, ρ 0 x := by
  intro a ha
  rcases ha.1.eq_or_lt with he|ha0
  · rw [he]
  obtain ⟨Ka, hKa, hgrad⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  obtain ⟨Kb, hKb, hlap⟩ := exists_abs_laplacian_radialCutoff_le (n := n)
  let η : ℕ → ℝ := fun k => ((k : ℝ)+1)⁻¹
  let ζ := fun k : ℕ => radialCutoff (n := n) ((k : ℝ)+1)
  let E := fun k s => ∫ x, ζ k x * ρ s x
  let D := fun s => densityScalarEvolution ε (ρ s) (u s) (PDE.divergence (u s))
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right ha.2
  have hs' : Ioo 0 a ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ha.2
  have hbound (k : ℕ) :
      |(E k a - E k 0) / (a - 0)| ≤ (Ka*η k*M + ε*(Kb*(η k)^2))*N := by
    have hk : (0 : ℝ) < (k : ℝ)+1 := by positivity
    have hz : ContDiff ℝ 2 (ζ k) := (radialCutoff_contDiff _).of_le (by simp)
    have hcz : HasCompactSupport (ζ k) := radialCutoff_hasCompactSupport hk
    have he : ContinuousOn (E k) (Icc 0 a) := by
      apply continuousOn_integral_of_compact_support (f := fun t x => ζ k x * ρ t x) hcz
      · exact (hz.continuous.comp continuous_snd).continuousOn.mul
          (hc.mono (show Icc 0 a ×ˢ (univ : Set (Point n)) ⊆ _ from fun _ h => ⟨hs h.1,h.2⟩))
      · intro t x _ hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hd (t : ℝ) (ht : t ∈ Ioo 0 a) :
        HasDerivAt (E k) (∫ x, ζ k x * D t x) t :=
      density_cutoff_hasDerivAt_integral (f := ρ) (D := D) isOpen_Ioo hz.continuous hcz
        (hc.mono (show Ioo 0 T ×ˢ (univ : Set (Point n)) ⊆ _ from
          fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩)) hD htime (hs' ht)
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (E k)
      (fun t => ∫ x, ζ k x * D t x) ha0 he hd
    rw [← ht']
    have htT := hs' ht
    have hl (x : Point n) : |Δ (ζ k) x| ≤ Kb*(η k)^2 := by
      rw [← hz.contDiffAt.coordinate_laplacian_eq_laplacian]
      exact hlap _ hk x
    have hη0 : 0 ≤ η k := by unfold η; positivity
    exact (mass_test_abs hz (hf t htT) (hu t htT) hcz (hi t (Ioo_subset_Icc_self htT))
      (hp t htT) (mul_nonneg hKa hη0) hε (hgrad _ hk) hl (hv t htT)).trans
        (mul_le_mul_of_nonneg_left (hn t htT) (by positivity))
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun k => E k t) atTop (𝓝 (∫ x, ρ t x)) :=
    PDE.Analysis.tendsto_integral_radialCutoff_mul (hi t ht)
  have hl := (((he a ha).sub (he 0 (hs ⟨le_rfl,ha0.le⟩))).div_const (a-0)).abs
  have hr := ((((hη.const_mul Ka).mul_const M).add
    (((hη.pow 2).const_mul Kb).const_mul ε)).mul_const N)
  have hh := le_of_tendsto_of_tendsto' hl hr hbound
  simp only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    abs_nonpos_iff,sub_zero,div_eq_zero_iff] at hh
  exact sub_eq_zero.mp (hh.resolve_right ha0.ne')

end
end EAS.Viscous
#print axioms EAS.Viscous.mass_conserved
