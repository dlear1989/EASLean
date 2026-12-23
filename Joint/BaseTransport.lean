import BaseKernelIdentity
import BasePath

open MeasureTheory Set EAS.MixedSobolev EAS.KernelYoung EAS.HomogeneousInterpolation
open scoped ENNReal
namespace EAS.Mild
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The transport equation in the velocity-space remark, with the full
convolution source in L², on the very same classical solution. -/
theorem InteriorPath.transport_convolution {n k : ℕ} [NeZero n] {σ T : ℝ}
    {Z : StateSpace n (k+1)} (c : InteriorPath σ Z T)
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ)
    {t : ℝ} (j : t ∈ Ioo 0 T) :
    let F := kernelVecConv σ (fun y => c.rho t y • c.vel t y)
    MemLp F 2 volume ∧ ∀ x, HasDerivAt (fun s => c.vel s x)
      (F x - (kernelScalarConv σ (c.rho t) x) • c.vel t x -
        fderiv ℝ (c.vel t) x (c.vel t x)) t := by
  let s : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self j⟩
  let R := (c.W s).1
  have er : ⇑(EAS.UniformTime.massClass R) =ᵐ[volume] c.rho t := c.density s
  have cr := (c.spaceR t s.property).continuous
  have cv := (c.spaceV t s.property).continuous
  have hi := (EAS.HomogeneousEmbedding.density_L1_representative _ _ er).1
  have hr : MemLp (c.rho t) 2 volume :=
    lt_of_le_of_lt (density_two R _ er) ENNReal.ofReal_lt_top
  have hb := continuous_class_bound _ cr
    ((sobolevBoundedBaseCLM_ae (EAS.UniformTime.orderBound hk) (densityHGraphCLM R)).trans
      ((mass_base R).symm.trans er))
  have hv := continuous_class_bound (c.W s).2.val.1 cv (c.velocity s)
  refine ⟨memLp_fullKernel_convolution_rho_smul_u_two hs hd ht hi hr cv hv,fun x => ?_⟩
  have h := c.equations.velocity t j x
  rw [EAS.TransportIdentity.physicalAlignment_eq_kernelVecConv_sub hi cr hb cv hv hs.le hd,
    add_comm, ← sub_eq_add_neg] at h
  exact h
end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.transport_convolution
