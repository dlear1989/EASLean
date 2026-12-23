import EASD.CharacteristicJoint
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

variable (c : EulerPath σ Z T)
include hk
theorem EulerPath.density_curve (γ : ℝ → Pt n) (hc : ContinuousOn γ (Icc 0 T))
    (he : ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt γ (c.vel s (γ s)) (Icc 0 T) s)
    (j : t ∈ Icc (0:ℝ) T) :
    c.rho t (γ t) = c.rho 0 (γ 0) *
      Real.exp (-(∫ s in (0:ℝ)..t, PDE.divergence (c.vel s) (γ s))) := by
  have hh : ContinuousOn (fun s => (s,γ s)) (Icc 0 T) := continuousOn_id.prodMk hc
  refine density_along_flow (r:=fun s => c.rho s (γ s))
    (D:=fun s => PDE.divergence (c.vel s) (γ s)) (c.rc.comp_continuousOn hh) ?_ ?_ j
  · have H := (c.dvel_joint hk).comp hh (fun _ a => ⟨a,mem_univ _⟩)
    apply (densityTraceCLM.continuous.comp_continuousOn H).congr
    intro s _
    exact density_divergence_eq_trace _ _ ((c.spaceV s).differentiable (by norm_num) _)
  · intro s a
    have hg := (he s (Ioo_subset_Icc_self a)).hasDerivAt (Icc_mem_nhds a.1 a.2)
    have H := derivative_on_curve c.rho (rhoRate c.rho c.vel).uncurry
      (fun p => fderiv ℝ (c.rho p.1) p.2)
      (fun r b x => (c.equations.density r (Ioo_subset_Icc_self b) x).hasDerivAt
        (Icc_mem_nhds b.1 b.2))
      (fun r _ x => ((c.spaceR r).differentiable one_ne_zero x).hasFDerivAt)
      c.rateR.continuousOn ((c.drho_joint hk).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      γ _ a hg
    simp only [Function.uncurry,rhoRate,driftR] at H
    convert! H using 1
    ring

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.density_curve

