import EASD.HighPassDerivativeLimit
import EASD.BoundedHkGraphInterpolation

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace SobolevSpace.GagliardoNirenberg Filter
open scoped ENNReal Sobolev Topology SchwartzMap

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Sharp interpolation passes from bounded Hk graphs to a derivative limit in
measure, using only uniform bounds for the two endpoint norms. -/
theorem Hk_graph_GN_limit {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : ℕ → W^{k,2}(ℝ^n)) (A B : ℝ),
      0 ≤ A → 0 ≤ B →
      (∀ i, ∀ᵐ x ∂volume, ‖baseRepresentative (H i) x‖ ≤ A) →
      (∀ i, ∀ a : Fin k → Fin n,
        lpNorm ((H i).val (derivIndexOfList (List.ofFn a) (by simp)) : Point n → ℝ)
          2 volume ≤ B) →
      ∀ (α : List (Fin n)) (_hα : 0 < α.length) (hαk : α.length < k)
        (d : Point n → ℝ),
      TendstoInMeasure volume (fun i => (H i).val (derivIndexOfList α hαk.le)) atTop d →
      MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := bounded_Hk_graph_interpolation (n := n) k
  refine ⟨C, hC, fun H A B hA hB hbase htop α hα hαk d hlim => ?_⟩
  have hest (i : ℕ) := hGN (H i) A B hA hB (hbase i) (htop i) α hα hαk
  have he : eLpNorm d (derivativeExponent k α.length) volume ≤
      ENNReal.ofReal (C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k)) := by
    apply eLpNorm_le_of_tendstoInMeasure _ hlim (fun i => (hest i).1.aestronglyMeasurable)
    apply Eventually.of_forall
    intro i
    rw [← ofReal_lpNorm (hest i).1]
    exact ENNReal.ofReal_le_ofReal (hest i).2
  refine ⟨he.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hnonneg : 0 ≤ C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hA _)) (Real.rpow_nonneg hB _)
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-- Global homogeneous Gagliardo--Nirenberg for the original bounded velocity
graph. Neither the datum nor its lower derivatives are assumed globally L2.
The returned derivative is a genuine weak derivative with the sharp exponents. -/
theorem global_homogeneous_GN {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (B : ℝ), 0 ≤ B → (∀ a : Fin k → Fin n, ‖U.val.2 a‖ ≤ B) →
      ∀ (α : List (Fin n)), 0 < α.length → α.length < k →
      ∃ d : Point n → ℝ,
        HasWeakDerivativeOn Set.univ α U.val.1 d ∧
        MemLp d (derivativeExponent k α.length) volume ∧
        lpNorm d (derivativeExponent k α.length) volume ≤
          C * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C0, hC0, happrox⟩ := EAS.HomogeneousEmbedding.controlled_highpass_graphs (n := n) (k := k)
  obtain ⟨C1, hC1, hlimit⟩ := Hk_graph_GN_limit (n := n) k
  refine ⟨C1 * C0, ?_, fun U B hB htop α hα hαk => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (sub_nonneg.mpr hC0)]
  obtain ⟨d, hd, _⟩ := EAS.MixedSobolev.homogeneous_intermediate_derivatives_local U
  let a := derivIndexOfList α hαk.le
  have hdα : HasWeakDerivativeOn Set.univ α U.val.1 (d a) := by
    exact (hd a).perm (derivIndexOfList_toList_perm α hαk.le)
  choose H hsplit hbase hrow using fun i : ℕ =>
    happrox U ((i : ℝ) + 1) (by have hi := Nat.cast_nonneg (α := ℝ) i; linarith)
  let K : 𝓢(Point n, ℝ) :=
    (𝓕⁻ EAS.HomogeneousEmbedding.cutoffSchwartz : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM
  have hlim := highpass_derivative_tendstoInMeasure K U.val.1 H hsplit α hα hαk.le (d a) hdα
  have htopH (i : ℕ) (b : Fin k → Fin n) :
      lpNorm ((H i).val (derivIndexOfList (List.ofFn b) (by simp)) : Point n → ℝ) 2 volume ≤ B :=
    (hrow i b).trans (htop b)
  obtain ⟨hm, hnorm⟩ := hlimit H (C0 * ‖U.val.1‖) B (by positivity) hB hbase htopH
    α hα hαk (d a) hlim
  refine ⟨d a, hdα, hm, hnorm.trans ?_⟩
  have hk : 0 < (k : ℝ) := by exact_mod_cast hα.trans hαk
  have hθ : 0 ≤ (α.length : ℝ) / k := div_nonneg (Nat.cast_nonneg _) hk.le
  have hpow : C0 ^ (1 - (α.length : ℝ) / k) ≤ C0 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hC0 (show 1 - (α.length : ℝ) / k ≤ 1 by linarith)
  rw [Real.mul_rpow (by linarith : 0 ≤ C0) (norm_nonneg U.val.1)]
  calc
    _ ≤ C1 * (C0 * ‖U.val.1‖ ^ (1 - (α.length : ℝ) / k)) * B ^ ((α.length : ℝ) / k) := by
      gcongr
    _ = _ := by ring

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.Hk_graph_GN_limit
#print axioms EAS.HomogeneousInterpolation.global_homogeneous_GN
