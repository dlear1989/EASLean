import EASD.MildHigher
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






open scoped Gradient Laplacian


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)



variable (hm : (n : ℝ) < 2 * m)
theorem gradient_same {V : VelocitySpace n (k+1) ℝ} {W : VelocitySpace n (m+1) ℝ}
    (h : V.val.1 = W.val.1) (i : Fin n) :
    homogeneousGradientBaseCLM hk i V = homogeneousGradientBaseCLM hm i W := by
  have hh := homogeneousGradientBaseCLM_weak hk i V
  rw [h] at hh
  apply Lp.ext
  simpa only [domainMeasure,Measure.restrict_univ] using
    hh.unique_ae isOpen_univ (homogeneousGradientBaseCLM_weak hm i W)

theorem jacobian_same {V : VField n k} {W : VField n m} (h : V.val.1 = W.val.1) :
    weakJacobianSize hk V = weakJacobianSize hm W := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg norm
  apply gradient_same hk hm
  exact congrArg (fun z => (EuclideanSpace.proj j : Pt n →L[ℝ] ℝ).compLp z) h

theorem bounded_same {V : DensitySpace n k} {W : DensitySpace n m}
    (h : massClass V = massClass W) :
    densityBoundedClass hk (densityHGraphCLM V) = densityBoundedClass hm (densityHGraphCLM W) := by
  have h1 := (mass_base V).trans (densityBoundedClass_ae hk _)
  rw [h] at h1
  apply Lp.ext
  exact h1.symm.trans ((mass_base W).trans (densityBoundedClass_ae hm _))

theorem density_gradient_same {V : DensitySpace n (k+1)} {W : DensitySpace n (m+1)}
    (h : massClass V = massClass W) :
    densityGradientSize hk (densityHGraphCLM V) = densityGradientSize hm (densityHGraphCLM W) := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg norm
  apply gradient_same hk hm
  exact bounded_same (orderBound hk) (orderBound hm) h

omit [NeZero n] in
theorem w11_same {V : DensitySpace n k} {W : DensitySpace n m}
    (h : massClass V = massClass W) : V.val.2 = W.val.2 := by
  have h1 := massClass_ae V
  rw [h] at h1
  apply VectorValued.baseCoordinateCLM_injective
  apply Lp.ext
  change ⇑(V.val.2.val (baseIndex n 1)) =ᵐ[domainMeasure n univ] ⇑(W.val.2.val (baseIndex n 1))
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    h1.symm.trans (massClass_ae W)

end
end EAS.Mild
#print axioms EAS.Mild.gradient_same
#print axioms EAS.Mild.jacobian_same
#print axioms EAS.Mild.bounded_same
#print axioms EAS.Mild.density_gradient_same
#print axioms EAS.Mild.w11_same