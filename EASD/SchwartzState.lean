import PDE.DistributionTheory.Schwartz.PartialDerivative
import PDE.Parabolic.Heat.Kernel.Schwartz
import EASD.ArticleGradient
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

open scoped SchwartzMap

theorem schwartz_word {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(Pt n,F)) (a : List (Fin n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MemLp (iteratedPartialDeriv a (⇑f)) p volume := by
  rw [← SchwartzMap.coe_iteratedLineDerivOp a f]
  exact SchwartzMap.memLp _ p volume

def schwartzSobolev (f : 𝓢(Pt n,ℝ)) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    GlobalSobolevSpace n m p where
  toFun := f
  memLp := by simpa [domainMeasure] using f.memLp p
  weak_derivs_inLp := by
    intro a _
    exact ⟨_,by simpa [domainMeasure] using schwartz_word f a p,
      hasWeakDerivativeOn_iteratedPartialDeriv (f.smooth ⊤) a⟩

theorem schwartz_initial (r : 𝓢(Pt n,ℝ)) (v : 𝓢(Pt n,Pt n)) (hp : ∀ x, 0 ≤ r x) (m : ℕ) :
    ∃ Z : StateSpace n (m+1), InitialFields Z r v := by
  obtain ⟨Z,hR,hV,_⟩ := exists_state (schwartzSobolev r (m+1) 2) (schwartzSobolev r 1 1)
    rfl v v.memLp_top (fun a => iteratedPartialDeriv (List.ofFn a) (⇑v))
    (fun a => schwartz_word v _ 2)
    (fun a => VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv (v.smooth ⊤) _)
  refine ⟨Z,?_,hV,r.continuous,v.continuous,hp⟩
  have hh := ((mem_densityGraph_iff_ae Z.1.val).mp Z.1.property).symm
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hh
  exact (massClass_ae Z.1).trans (hh.trans hR)

end
end EAS.Mild
#print axioms EAS.Mild.schwartz_word
#print axioms EAS.Mild.schwartz_initial

