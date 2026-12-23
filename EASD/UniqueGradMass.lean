import EASD.UniqueVelSpace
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

variable [NeZero n] {σ : ℝ} {Z : StateSpace n (k+1)} (c : EulerPath σ Z T)

open SobolevSpace.GraphSpace.DifferenceQuotient
omit [NeZero n] in
theorem EulerPath.grad_mass (j : t ∈ Icc (0:ℝ) T) :
    Integrable (fderiv ℝ (c.rho t)) ∧ (∫ x, ‖fderiv ℝ (c.rho t) x‖) ≤ n * ‖c.W‖ := by
  let s : Icc (0:ℝ) T := ⟨t,j⟩
  let W := c.W s
  let R : W^{1,1}(ℝ^n) := VectorValued.scalarEquiv W.1.val.2
  have hr : baseRepresentative R =ᵐ[volume] c.rho t :=
    (massClass_ae W.1).symm.trans (c.density s)
  let D := fun i x => ‖PDE.partialDeriv i (c.rho t) x‖
  have hd (i : Fin n) : Integrable (D i) ∧ (∫ x, D i x) ≤ ‖c.W‖ := by
    let V := toVolume (R.val (singleDerivIndex n i))
    have he : ⇑V =ᵐ[volume] PDE.partialDeriv i (c.rho t) :=
      (toVolume_ae _).trans (first_ae (m:=0) R i (c.spaceR t) hr)
    have ha := density_L1_representative _ _ he
    refine ⟨ha.1.norm,ha.2.le.trans ?_⟩
    unfold V
    rw [toVolume.norm_map]
    apply (wkpCoordinateCLM_norm_le _ R).trans
    exact (norm_snd_le _).trans ((norm_fst_le W).trans (c.bound s))
  have hs : Integrable (fun x => ∑ i, D i x) :=
    integrable_finsetSum Finset.univ (fun i _ => (hd i).1)
  have hc := (c.spaceR t).continuous_fderiv one_ne_zero
  have hi := hs.mono' hc.aestronglyMeasurable
    (Eventually.of_forall (PDE.norm_fderiv_le_sum_norm_partialDeriv (c.rho t)))
  refine ⟨hi,(integral_mono hi.norm hs
    (PDE.norm_fderiv_le_sum_norm_partialDeriv (c.rho t))).trans ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => (hd i).1)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hd i).2)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.grad_mass

