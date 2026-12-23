import EASD.AdvectionLocal
import EASD.HomogeneousProductGraph
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

abbrev ScalarFlow (n k : ℕ) := VelocitySpace n (k+1) ℝ

def advScalarRows (hk : (n : ℝ) < 2 * k) (i : Fin n) (U V : ScalarFlow n k) :
    Ambient n k ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holder ∞ U.val.1 (homogeneousGradientBaseCLM hk i V),
   fun a => ((derivativeSplits (List.ofFn a)).map
     (fun q => homogeneousLeibnizTermCLM (Nat.succ_pos k) q.1 (q.2 ++ [i]) U V)).sum)

theorem advScalar_top (i : Fin n) (U V : ScalarFlow n k) (f g : Pt n → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hU : ⇑U.val.1 =ᵐ[volume] f) (hV : ⇑V.val.1 =ᵐ[volume] g) (a : Fin k → Fin n) :
    ⇑((advScalarRows hk i U V).2 a) =ᵐ[volume]
      iteratedPartialDeriv (List.ofFn a) (fun x => f x * partialDeriv i g x) := by
  have ht := lp_list_sum_ae (derivativeSplits (List.ofFn a))
    (fun q => homogeneousLeibnizTermCLM (Nat.succ_pos k) q.1 (q.2 ++ [i]) U V)
    (fun q x => iteratedPartialDeriv q.1 f x * iteratedPartialDeriv (q.2 ++ [i]) g x)
    (fun q hq => homogeneousLeibnizTermCLM_smooth_ae (Nat.succ_pos k) q.1 (q.2 ++ [i])
      (by have h := derivativeSplits_length hq; simp only [List.length_ofFn] at h
          simp only [List.length_append, List.length_singleton]; omega) U V f g hf hg hU hV)
  apply ht.trans
  apply EventuallyEq.of_eq
  funext x
  rw [iteratedPartialDeriv_mul_eq_sum_split (List.ofFn a) f (partialDeriv i g) hf
    (contDiff_top_iteratedPartialDeriv hg [i])]
  simp only [iteratedPartialDeriv_append_single]

theorem advScalar_continuous (i : Fin n) :
    Continuous (fun p : ScalarFlow n k × ScalarFlow n k => advScalarRows hk i p.1 p.2) := by
  have hsum (L : List (List (Fin n) × List (Fin n))) :
      Continuous (fun p : ScalarFlow n k × ScalarFlow n k =>
        (L.map (fun q => homogeneousLeibnizTermCLM (Nat.succ_pos k) q.1 (q.2 ++ [i]) p.1 p.2)).sum) := by
    induction L with
    | nil => exact continuous_const
    | cons q L ih =>
      simpa only [List.map_cons, List.sum_cons] using
        (homogeneousLeibnizTermCLM_continuous (Nat.succ_pos k) q.1 (q.2 ++ [i])).fun_add ih
  unfold advScalarRows
  apply Continuous.prodMk
  · have hc := (bilinear_continuous ((ContinuousLinearMap.mul ℝ ℝ).holderL
      (volume : Measure (Pt n)) ∞ ∞ ∞)).comp
      (((homogeneousBaseVolumeCLM (n := n) (k := k+1)).continuous.comp continuous_fst).prodMk
        ((homogeneousGradientBaseCLM hk i).continuous.comp continuous_snd))
    exact hc
  exact continuous_pi fun a => hsum (derivativeSplits (List.ofFn a))

end
end EAS.Mild
#print axioms EAS.Mild.advScalarRows
#print axioms EAS.Mild.advScalar_top
#print axioms EAS.Mild.advScalar_continuous