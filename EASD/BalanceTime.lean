import EASD.BalanceRate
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

theorem window_cont {q : ℝ → Pt n → ℝ} (h : Continuous q.uncurry) (j : ℕ) :
    ContinuousOn (fun s => window j (q s)) (Icc (0:ℝ) t) := by
  apply continuousOn_integral_of_compact_support
    (f:=fun s x => radialCutoff ((j:ℝ)+1) x * q s x)
    (radialCutoff_hasCompactSupport (by positivity : 0 < (j:ℝ)+1))
  · exact (((radialCutoff_contDiff _).continuous.comp continuous_snd).mul h).continuousOn
  · intro r x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem window_time {q D : ℝ → Pt n → ℝ} (hq : Continuous q.uncurry)
    (hd : Continuous D.uncurry)
    (he : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun r => q r x) (D s x) s)
    (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) :
    (∫ s in Ioc (0:ℝ) t, window j (D s)) = window j (q t) - window j (q 0) := by
  rw [← intervalIntegral.integral_of_le ht.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (window_cont hq j) ?_ ?_
  · intro s hs
    exact density_cutoff_hasDerivAt_integral (D:=D) isOpen_Ioo
      (radialCutoff_contDiff _).continuous (radialCutoff_hasCompactSupport (by positivity))
      hq.continuousOn hd.continuousOn he ⟨hs.1,hs.2.trans_le ht.2⟩
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact window_cont hd j)

end
end EAS.Mild
#print axioms EAS.Mild.window_cont
#print axioms EAS.Mild.window_time

