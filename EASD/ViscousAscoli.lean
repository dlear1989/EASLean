import Mathlib.Topology.UniformSpace.Ascoli
import EASD.ViscousTimedFamily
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

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

theorem compact_extraction {X F : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [NormedAddCommGroup F] [ProperSpace F] (f : ℕ → X → F)
    (he : Equicontinuous f) {M : ℝ} (hb : ∀ j x, ‖f j x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(X,F), ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (f ∘ φ) g atTop K := by
  let u : ℕ → C(X,F) := fun j => ⟨f j,he.continuous j⟩
  have : T2Space (UniformOnFun X F {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range u)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun v : C(X,F) => ⇑v) (𝔖 := {K : Set X | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      choose r hr using fun v : range u => v.property
      have ha : (fun v : C(X,F) => ⇑v) ∘ (Subtype.val : range u → C(X,F)) = f ∘ r := by
        funext v
        exact congrArg (fun w : C(X,F) => ⇑w) (hr v).symm
      rw [ha]
      exact (he.comp r).equicontinuousOn K
    · intro K _ x _
      refine ⟨Metric.closedBall 0 M,isCompact_closedBall _ _,?_⟩
      rintro _ ⟨j,rfl⟩
      exact mem_closedBall_zero_iff.mpr (hb j x)
  obtain ⟨g,_,φ,hφ,hg⟩ := hc.tendsto_subseq (x := u) (fun j => subset_closure (mem_range_self j))
  exact ⟨φ,hφ,g,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hg⟩

end
end EAS.Mild
#print axioms EAS.Mild.compact_extraction

