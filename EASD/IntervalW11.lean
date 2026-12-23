import EASD.IntervalSolution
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

open SobolevSpace.GraphSpace.DifferenceQuotient
theorem mass_gradient_bound (W : StateSpace n (k+1)) (f : Pt n → ℝ)
    (hf : ContDiff ℝ 1 f) (hw : ⇑(massClass W.1) =ᵐ[volume] f) :
    (∫ x, ‖fderiv ℝ f x‖) ≤ n * ‖W‖ := by
  let R : W^{1,1}(ℝ^n) := VectorValued.scalarEquiv W.1.val.2
  have hr : baseRepresentative R =ᵐ[volume] f :=
    (massClass_ae W.1).symm.trans hw
  let D := fun i x => ‖PDE.partialDeriv i f x‖
  have hd (i : Fin n) : Integrable (D i) ∧ (∫ x, D i x) ≤ ‖W‖ := by
    let V := toVolume (R.val (singleDerivIndex n i))
    have he : ⇑V =ᵐ[volume] PDE.partialDeriv i f :=
      (toVolume_ae _).trans (first_ae (m:=0) R i hf hr)
    have ha := density_L1_representative _ _ he
    refine ⟨ha.1.norm,ha.2.le.trans ?_⟩
    unfold V
    rw [toVolume.norm_map]
    apply (wkpCoordinateCLM_norm_le _ R).trans
    exact (norm_snd_le _).trans (norm_fst_le W)
  have hs : Integrable (fun x => ∑ i, D i x) :=
    integrable_finsetSum Finset.univ (fun i _ => (hd i).1)
  have hc := hf.continuous_fderiv one_ne_zero
  have hi := hs.mono' hc.aestronglyMeasurable
    (Eventually.of_forall (PDE.norm_fderiv_le_sum_norm_partialDeriv f))
  refine (integral_mono hi.norm hs
    (PDE.norm_fderiv_le_sum_norm_partialDeriv f)).trans ?_
  rw [integral_finsetSum Finset.univ (fun i _ => (hd i).1)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hd i).2)

variable {σ : ℝ} {Z : StateSpace n (k+1)}
theorem EulerPath.grad_mass_cont (c : EulerPath σ Z T) (s : Icc (0:ℝ) T) :
    Tendsto (fun r : Icc (0:ℝ) T =>
      ∫ y, ‖fderiv ℝ (c.rho r) y - fderiv ℝ (c.rho s) y‖) (𝓝 s) (𝓝 0) := by
  have hh : Tendsto (fun r => n * ‖c.W r - c.W s‖) (𝓝 s) (𝓝 0) := by
    simpa using! (((c.W.continuous.tendsto s).sub_const (c.W s)).norm.const_mul (n:ℝ))
  refine squeeze_zero (fun r => integral_nonneg fun _ => norm_nonneg _) ?_ hh
  intro r
  have he : ⇑(massMap ((c.W r).1 - (c.W s).1)) =ᵐ[volume] c.rho r - c.rho s := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((c.density r).sub (c.density s))
  have h := mass_gradient_bound (c.W r - c.W s) (c.rho r - c.rho s) ((c.spaceR r).sub (c.spaceR s)) he
  have hx (x) : fderiv ℝ (c.rho r - c.rho s) x =
      fderiv ℝ (c.rho r) x - fderiv ℝ (c.rho s) x :=
    (((c.spaceR r).differentiable one_ne_zero x).hasFDerivAt.sub
      ((c.spaceR s).differentiable one_ne_zero x).hasFDerivAt).fderiv
  simp_rw [hx] at h
  exact h

end
end EAS.Mild
#print axioms EAS.Mild.mass_gradient_bound
#print axioms EAS.Mild.EulerPath.grad_mass_cont

