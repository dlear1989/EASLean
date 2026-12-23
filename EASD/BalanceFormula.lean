import EASD.BalanceWeight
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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

variable (c : ClassicalEuler σ Z T)

omit [NeZero n] in
theorem ClassicalEuler.weight_balance {f D g : ℝ → Pt n → ℝ} {M B : ℝ}
    (hf : Continuous f.uncurry) (hd : Continuous D.uncurry)
    (ht : ∀ s ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun r => f r x) (D s x) s)
    (ha : ∀ s ∈ Icc (0:ℝ) T, ContDiff ℝ 1 (f s) ∧ (∀ x, ‖f s x‖ ≤ M) ∧
      (∀ x, D s x + fderiv ℝ (f s) x (c.vel s x) = g s x) ∧ (∀ x, ‖g s x‖ ≤ B))
    (j : t ∈ Icc (0:ℝ) T) :
    (∫ s in Ioc (0:ℝ) t, ∫ x, c.rho s x * g s x) =
      (∫ x, c.rho t x * f t x) - ∫ x, c.rho 0 x * f 0 x := by
  let d := fun s x => rhoRate c.rho c.vel s x * f s x + c.rho s x * D s x
  refine balance_integral (q:=fun s x => c.rho s x * f s x) (D:=d)
    (F:=fun s x => c.rho s x * g s x) (u:=c.vel) (V:=‖Z.2.val.1‖)
    (N:=‖massClass Z.1‖ * M) (B:=‖massClass Z.1‖ * B)
    (c.asPath.rc.mul hf) ((c.rateR.mul hf).add (c.asPath.rc.mul hd)) ?_ ?_ j
  · intro s hs x
    exact ((c.equations.density s (Ioo_subset_Icc_self hs) x).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).mul (ht s hs x)
  · intro s hs
    obtain ⟨a,b,e,h⟩ := ha s hs
    have hg : Continuous (g s) := by
      rw [show g s = fun x => D s x + fderiv ℝ (f s) x (c.vel s x) from funext fun x => (e x).symm]
      exact (hd.comp (continuous_const.prodMk continuous_id)).add
        ((a.continuous_fderiv one_ne_zero).clm_apply (c.spaceV s).continuous)
    obtain ⟨hi,hn⟩ := c.weight_bound hs a.continuous b
    obtain ⟨hi',hn'⟩ := c.weight_bound hs hg h
    refine ⟨(c.spaceR s).mul a,(c.spaceV s).of_le (by norm_num),hi,hi',?_,c.speed s hs,hn,hn'⟩
    intro x
    rw [← e x]
    exact weight_drift (c.spaceR s) a (D s) x

end
end EAS.Mild
#print axioms EAS.Mild.ClassicalEuler.weight_balance

