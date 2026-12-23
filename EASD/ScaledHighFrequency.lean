import EASD.ScaledParametrix

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- A finite family of bounded multipliers whose weighted versions are bounded
reconstructs an actual Hk distribution from L2 data. -/
theorem finite_multipliers_memSobolev {n : ℕ} (k : ℕ)
    (c : Fin n → Point n → ℂ)
    (hc : ∀ j, (c j).HasTemperateGrowth)
    (hcb : ∀ j, MemLp (c j) ∞ volume)
    (hcw : ∀ j, MemLp (fun ξ => (besselWeight k ξ : ℂ) * c j ξ) ∞ volume)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Point n))) :
    ∃ h : Lp ℂ 2 (volume : Measure (Point n)),
      (h : 𝓢'(Point n, ℂ)) =
        ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (c j) (g j : 𝓢'(Point n, ℂ)) ∧
      TemperedDistribution.MemSobolev (k : ℝ) 2 (𝓕⁻ (h : 𝓢'(Point n, ℂ))) := by
  let w : Point n → ℂ := fun ξ => (besselWeight k ξ : ℂ)
  have hw : w.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (weight_temperate k)
  let C (j : Fin n) : Lp ℂ ∞ (volume : Measure (Point n)) := (hcb j).toLp (c j)
  let CW (j : Fin n) : Lp ℂ ∞ (volume : Measure (Point n)) :=
    (hcw j).toLp (fun ξ => w ξ * c j ξ)
  let H : Lp ℂ 2 (volume : Measure (Point n)) := ∑ j, C j • g j
  let HW : Lp ℂ 2 (volume : Measure (Point n)) := ∑ j, CW j • g j
  have hH : (H : 𝓢'(Point n, ℂ)) =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ (c j) (g j : 𝓢'(Point n, ℂ)) := by
    change (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ j, C j • g j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Lp.toTemperedDistribution_smul_eq (hc j) (hcb j) (g j)
  have hHW : (HW : 𝓢'(Point n, ℂ)) =
      ∑ j : Fin n, TemperedDistribution.smulLeftCLM ℂ
        (fun ξ => w ξ * c j ξ) (g j : 𝓢'(Point n, ℂ)) := by
    change (Lp.toTemperedDistributionCLM ℂ volume 2) (∑ j, CW j • g j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Lp.toTemperedDistribution_smul_eq (hw.mul (hc j)) (hcw j) (g j)
  refine ⟨H, hH, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr ?_⟩
  refine ⟨HW, ?_⟩
  rw [fourier_fourierInv_eq, hH, map_sum, hHW]
  apply Finset.sum_congr rfl
  intro j _
  change TemperedDistribution.smulLeftCLM ℂ w
    (TemperedDistribution.smulLeftCLM ℂ (c j) (g j : 𝓢'(Point n, ℂ))) =
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => w ξ * c j ξ) (g j : 𝓢'(Point n, ℂ))
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hc j) hw]
  exact congrArg (fun q : Point n → ℂ => TemperedDistribution.smulLeftCLM ℂ q
    (g j : 𝓢'(Point n, ℂ))) (funext fun ξ => mul_comm _ _)

/-- At each positive spatial scale R>=1 the genuine high-pass part of a bounded
homogeneous datum is Hk. No global L2 assumption is imposed on the datum. -/
theorem scaled_high_part_memSobolev {n : ℕ} [NeZero n] {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (u : Lp ℂ ∞ (volume : Measure (Point n)))
    (v : Fin n → Lp ℂ 2 (volume : Measure (Point n)))
    (hv : ∀ j, SobolevSpace.VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) u (v j)) :
    ∃ h : Lp ℂ 2 (volume : Measure (Point n)),
      TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ))
        (𝓕 (u : 𝓢'(Point n, ℂ))) = (h : 𝓢'(Point n, ℂ)) ∧
      TemperedDistribution.MemSobolev (k : ℝ) 2 (𝓕⁻ (h : 𝓢'(Point n, ℂ))) := by
  obtain ⟨B, _, hB⟩ := scaled_weighted_coefficient_bound (n := n) hR k
  have hw (ξ : Point n) : 1 ≤ besselWeight k ξ :=
    Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) (by positivity)
  have hcb (j : Fin n) : MemLp (scaledCoefficient R k j) ∞ volume := by
    apply memLp_top_of_bound
      (scaledCoefficient_temperate R k j).1.continuous.aestronglyMeasurable B
    apply ae_of_all
    intro ξ
    calc
      _ ≤ besselWeight k ξ * ‖scaledCoefficient R k j ξ‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (hw ξ)
      _ = ‖(besselWeight k ξ : ℂ) * scaledCoefficient R k j ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hw ξ))]
      _ ≤ B := hB j ξ
  have hcw (j : Fin n) :
      MemLp (fun ξ => (besselWeight k ξ : ℂ) * scaledCoefficient R k j ξ) ∞ volume :=
    memLp_top_of_bound
      ((Complex.ofRealCLM.hasTemperateGrowth.comp (weight_temperate k)).mul
        (scaledCoefficient_temperate R k j)).1.continuous.aestronglyMeasurable B
      (ae_of_all _ (hB j))
  obtain ⟨h, heq, hmem⟩ := finite_multipliers_memSobolev k (scaledCoefficient R k)
    (scaledCoefficient_temperate R k) hcb hcw (fun j => 𝓕 (v j))
  refine ⟨h, ?_, hmem⟩
  rw [scaled_reconstruct_tempered, heq]
  apply Finset.sum_congr rfl
  intro j _
  rw [pure_fourier_of_weak k j u (v j) (hv j)]

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.finite_multipliers_memSobolev
#print axioms EAS.HomogeneousEmbedding.scaled_high_part_memSobolev
