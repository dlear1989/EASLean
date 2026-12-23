import EASD.CompactInterpolationLimit

open MeasureTheory SobolevSpace SobolevSpace.GagliardoNirenberg Filter
open scoped ENNReal Topology

namespace EAS.HomogeneousInterpolation

/-- L² convergence implies an eventual upper bound arbitrarily close to the
specified endpoint norm, without replacing it by a function-dependent constant. -/
theorem eventually_lpNorm_upper_L2 {n : ℕ}
    (v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : MemLp g 2 volume) {B : ℝ} (hB : lpNorm g 2 volume ≤ B)
    (hlim : Tendsto (fun i => eLpNorm (v i - g) 2 volume) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, lpNorm (v i) 2 volume ≤ B + δ := by
  have hreal : Tendsto (fun i => lpNorm (v i - g) 2 volume) atTop (𝓝 0) := by
    simpa only [toReal_eLpNorm, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim
  filter_upwards [hreal.eventually (gt_mem_nhds hδ)] with i hi
  exact (lpNorm_le_lpNorm_add_lpNorm_sub' (f := v i) hg (by norm_num)).trans (by linarith)

/-- Sharp interpolation bounds for bounded Hk data, depending only on the
LInfinity bound and the TOP derivative bound. The input is still Hk; applying
this to the original homogeneous velocity requires a separate approximation
construction and is not asserted here. -/
theorem bounded_Hk_interpolation {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : GlobalSobolevSpace n k 2) (A B : ℝ),
      0 ≤ A → 0 ≤ B → (∀ᵐ x ∂volume, ‖u.toFun x‖ ≤ A) →
      ∀ G : (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ a, MemLp (G a) 2 volume) →
      (∀ a, HasWeakDerivativeOn Set.univ (List.ofFn a) u.toFun (G a)) →
      (∀ a, lpNorm (G a) 2 volume ≤ B) →
      ∀ α : List (Fin n), 0 < α.length → α.length < k →
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp g 2 volume ∧ HasWeakDerivativeOn Set.univ α u.toFun g ∧
        MemLp g (derivativeExponent k α.length) volume ∧
        lpNorm g (derivativeExponent k α.length) volume ≤
          C * A ^ (1 - (α.length : ℝ) / k) * B ^ ((α.length : ℝ) / k) := by
  obtain ⟨C, hC, htransfer⟩ := compact_GN_limit (n := n) k
  refine ⟨C, hC, fun u A B hA hB hu G hG hGw hGn α hα hαk => ?_⟩
  have hk : 0 < k := hα.trans hαk
  obtain ⟨v, hv, hvc, hvA, _, happrox⟩ := exists_bounded_globalApproximation_Wkp
    (Approximation.standardMollifier n) 2 (by norm_num) k u hu
  have hbase (i : ℕ) : lpNorm (v i) ∞ volume ≤ A := by
    have he : eLpNorm (v i) ∞ volume ≤ ENNReal.ofReal A := by
      rw [eLpNorm_exponent_top (hv i).continuous.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hvA i))
    simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hA] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have htop (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in atTop, maxDerivativeLpNorm k k (v i) ≤ B + δ := by
    have hword (a : Fin k → Fin n) :
        ∀ᶠ i in atTop, lpNorm (PDE.iteratedPartialDeriv (List.ofFn a) (v i)) 2 volume ≤ B + δ := by
      obtain ⟨g, hg, hw, hlim⟩ := happrox (List.ofFn a) (by simp)
      have hae : g =ᵐ[volume] G a := by
        simpa only [domainMeasure, Measure.restrict_univ] using hw.unique_ae isOpen_univ (hGw a)
      have hnorm : lpNorm g 2 volume ≤ B := by
        have heq : lpNorm g 2 volume = lpNorm (G a) 2 volume := by
          change (eLpNorm g 2 volume).toReal = (eLpNorm (G a) 2 volume).toReal
          rw [eLpNorm_congr_ae hae]
        exact heq.trans_le (hGn a)
      apply eventually_lpNorm_upper_L2 _ g hg hnorm _ hδ
      change Tendsto (fun i => eLpNorm (fun x =>
        PDE.iteratedPartialDeriv (List.ofFn a) (v i) x - g x) 2 volume) atTop (𝓝 0)
      exact hlim
    filter_upwards [Filter.eventually_all.mpr hword] with i hi
    apply Finset.sup'_le
    intro a _
    simpa only [derivativeExponent_self hk] using hi a
  obtain ⟨g, hg, hwg, hvg⟩ := happrox α hαk.le
  have hresult := htransfer v (fun i => (hv i).of_le (by simp)) hvc A B hA hB hbase htop
    α hα hαk g
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hvg)
  exact ⟨g, hg, hwg, hresult.1, hresult.2⟩

end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.eventually_lpNorm_upper_L2
#print axioms EAS.HomogeneousInterpolation.bounded_Hk_interpolation
