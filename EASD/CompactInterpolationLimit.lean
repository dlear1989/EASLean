import EASD.CompactHomogeneousInterpolation
import PDE.Spaces.Sobolev.Inequalities.GagliardoNirenberg.Weak

open MeasureTheory SobolevSpace.GagliardoNirenberg Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation

/-- The homogeneous norm estimate survives convergence in measure of a
specified derivative, when the compact approximants have the endpoint bounds.
No L² assumption is imposed on the limiting derivative here. -/
theorem compact_GN_limit {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, ContDiff ℝ k (v i)) → (∀ i, HasCompactSupport (v i)) →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ i, lpNorm (v i) ∞ volume ≤ A) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, maxDerivativeLpNorm k k (v i) ≤ B + δ) →
      ∀ α : List (Fin n), 0 < α.length → α.length < k →
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      TendstoInMeasure volume (fun i => PDE.iteratedPartialDeriv α (v i)) atTop g →
      MemLp g (derivativeExponent k α.length) volume ∧
        lpNorm g (derivativeExponent k α.length) volume ≤
          C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, hGN⟩ := compact_homogeneous_GN (n := n) k
  refine ⟨C, hC, fun v hv hvc A B hA hB hbase htop α hα hαk g hlim => ?_⟩
  have hk : 0 < (k : ℝ) := by exact_mod_cast hα.trans hαk
  have hθ0 : 0 ≤ (α.length : ℝ) / k := div_nonneg (Nat.cast_nonneg _) hk.le
  have hθ1 : 0 ≤ 1 - (α.length : ℝ) / k := by
    have := (div_lt_one hk).mpr (show (α.length : ℝ) < k by exact_mod_cast hαk)
    linarith
  have hder (i : ℕ) : MemLp (PDE.iteratedPartialDeriv α (v i)) (derivativeExponent k α.length) volume :=
    (PDE.contDiff_iteratedPartialDeriv_of_le (hv i) α hαk.le).continuous.memLp_of_hasCompactSupport
      ((hvc i).iteratedPartialDeriv α)
  have he (δ : ℝ) (hδ : 0 < δ) : eLpNorm g (derivativeExponent k α.length) volume ≤
      ENNReal.ofReal (C * A ^ (1 - (α.length : ℝ) / k) * (B + δ) ^ ((α.length : ℝ) / k)) := by
    apply eLpNorm_le_of_tendstoInMeasure _ hlim (fun i => (hder i).aestronglyMeasurable)
    filter_upwards [htop δ hδ] with i hi
    rw [← ofReal_lpNorm (hder i)]
    apply ENNReal.ofReal_le_ofReal
    apply (hGN (v i) (hv i) (hvc i) α hα hαk).trans
    have hpA := Real.rpow_le_rpow (lpNorm_nonneg (f := v i)) (hbase i) hθ1
    have hpB := Real.rpow_le_rpow (maxDerivativeLpNorm_nonneg k k (v i)) hi hθ0
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpA (by linarith)) hpB
      (Real.rpow_nonneg (maxDerivativeLpNorm_nonneg k k (v i)) _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg hA _))
  have hmem : MemLp g (derivativeExponent k α.length) volume :=
    (he 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hreal (δ : ℝ) (hδ : 0 < δ) : lpNorm g (derivativeExponent k α.length) volume ≤
      C * A ^ (1 - (α.length : ℝ) / k) * (B + δ) ^ ((α.length : ℝ) / k) := by
    have hnonneg : 0 ≤ C * A ^ (1 - (α.length : ℝ) / k) * (B + δ) ^ ((α.length : ℝ) / k) := by
      apply mul_nonneg
      · exact mul_nonneg (by linarith) (Real.rpow_nonneg hA _)
      · exact Real.rpow_nonneg (by linarith) _
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hnonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (he δ hδ)
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hBlim : Tendsto (fun i => B + δ i) atTop (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ
  have hR : Tendsto (fun i => C * A ^ (1 - (α.length : ℝ) / k) * (B + δ i) ^ ((α.length : ℝ) / k))
      atTop (𝓝 (C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k))) :=
    tendsto_const_nhds.mul (hBlim.rpow_const (Or.inr hθ0))
  exact ⟨hmem, ge_of_tendsto hR (Eventually.of_forall fun i => hreal (δ i) (by dsimp [δ]; positivity))⟩

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.compact_GN_limit
