import EASD.LifeDQ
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

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

def EulerPath.jRate (K t : ℝ) :=
  c.jSource t + (2*((n:ℝ)*c.G t)+K*‖Z.2.val.1‖)*c.J t

include hk
theorem EulerPath.jRate_cont (K : ℝ) : Continuous (c.jRate K) := by
  obtain ⟨hg,hh⟩ := c.jet_cont hk
  have hj := c.J_cont
  unfold EulerPath.jRate EulerPath.jSource
  fun_prop

include hs hd in
theorem EulerPath.J_estimate (hp : NonnegativeData Z) {K : ℝ}
    (hK : 0 ≤ K) (hr : ∀ R : ℝ, 0 < R → ∀ x : Pt n,
      ‖fderiv ℝ (radialCutoff R) x‖ ≤ K * R⁻¹) (jt : t ∈ Icc (0:ℝ) T) :
    c.J t ≤ c.J 0 + (n:ℝ)*accum (c.jRate K) t := by
  have hh (i : Fin n) : ‖c.gradRow i t‖ ≤ ‖c.gradRow i 0‖ + accum (c.jRate K) t := by
    refine accum_limit (f:=fun a => ‖c.gradRow i a‖)
      (fun j a => ‖c.diffRow i (1/((j:ℝ)+1)) a‖) ?_ (fun a => (c.diff_limit i a).norm) t jt
    intro j a ja
    let h := 1/((j:ℝ)+1)
    have he (r) : ‖c.diffRow i h r‖ = ∫ x, ‖spatialDQ i h (c.R r) x‖ :=
      (density_L1_representative _ _ (c.diff_ae i h r)).2.symm
    rw [he,he]
    exact (c.dq_transport hk hs hd hp i (h:=h) (by unfold h; positivity)).estimate
      hK hr (c.jRate_cont hk K) (fun _ => le_rfl) a ja
  simpa only [EulerPath.J,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.jRate_cont
#print axioms EAS.Mild.EulerPath.J_estimate

