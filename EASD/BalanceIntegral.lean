import EASD.BalanceTime
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

open scoped NNReal
variable {T : ℝ}

theorem balance_integral {q D F : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n} {V N B : ℝ}
    (hq : Continuous q.uncurry) (hd : Continuous D.uncurry)
    (he : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun r => q r x) (D s x) s)
    (ha : ∀ s ∈ Icc (0:ℝ) T,
      ContDiff ℝ 1 (q s) ∧ ContDiff ℝ 1 (u s) ∧ Integrable (q s) ∧ Integrable (F s) ∧
      (∀ x, D s x = driftR (q s) (u s) x + F s x) ∧
      (∀ x, ‖u s x‖ ≤ V) ∧ (∫ x, ‖q s x‖) ≤ N ∧ (∫ x, ‖F s x‖) ≤ B)
    (ht : t ∈ Icc (0:ℝ) T) :
    (∫ s in Ioc (0:ℝ) t, ∫ x, F s x) = (∫ x, q t x) - ∫ x, q 0 x := by
  obtain ⟨K,hK,hk⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  have H (s) (j : s ∈ Ioc (0:ℝ) t) :
      (∀ i, ‖window i (D s)‖ ≤ N * (K * V) + B) ∧
        Tendsto (fun i => window i (D s)) atTop (𝓝 (∫ x, F s x)) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := ha s ⟨j.1.le,j.2.trans ht.2⟩
    exact balance_rate a b (hd.comp (continuous_const.prodMk continuous_id)) c d e f g h hK hk
  have hl : Tendsto (fun i => ∫ s in Ioc (0:ℝ) t, window i (D s)) atTop
      (𝓝 (∫ s in Ioc (0:ℝ) t, ∫ x, F s x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => N * (K*V) + B) ?_
      (integrableOn_const (by simp)) ?_ ?_
    · intro i
      exact ((window_cont hd i).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro i
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s j
      exact (H s j).1 i
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s j
      exact (H s j).2
  simp_rw [window_time hq hd he ht] at hl
  have h0 := (ha 0 (left_mem_Icc.mpr (ht.1.trans ht.2))).2.2.1
  exact tendsto_nhds_unique hl ((PDE.Analysis.tendsto_integral_radialCutoff_mul
    (ha t ht).2.2.1).sub (PDE.Analysis.tendsto_integral_radialCutoff_mul h0))

end
end EAS.Mild
#print axioms EAS.Mild.balance_integral

