import BaseStrong
import EASD.HomogeneousMap
open MeasureTheory Filter SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev Topology
namespace EAS.HomogeneousEmbedding
noncomputable section
set_option maxHeartbeats 1000000
variable {n k : ℕ} [NeZero n]

theorem vector_integer_path {I : Type*} [TopologicalSpace I] (hk : 1 ≤ k)
    (U : I → VelocitySpace n k (Point n)) (hc : Continuous U)
    (v : C(I,Lp (Point n) 2 (volume : Measure (Point n))))
    (f : I → Point n → Point n)
    (hu : ∀ s, ⇑(U s).val.1 =ᵐ[volume] f s) (hv : ∀ s, ⇑(v s) =ᵐ[volume] f s) :
    ∃ Q : C(I,Fin n → W^{k,2}(ℝ^n)), ∀ s i,
      baseRepresentative (Q s i) =ᵐ[volume] fun x => f s x i := by
  let L := fun i => (EuclideanSpace.proj i : Point n →L[ℝ] ℝ)
  let w := fun i s => (L i).compLp (v s)
  have he (i s) : ⇑(w i s) =ᵐ[volume] fun x => f s x i :=
    ((L i).coeFn_compLp' (v s)).trans ((hv s).fun_comp (L i))
  have hg (i s) : ⇑(w i s) =ᵐ[volume] (mapHomogeneous (L i) (U s)).val.1 :=
    (he i s).trans (((L i).coeFn_compLp' (U s).val.1).trans
      ((hu s).fun_comp (L i))).symm
  have ht (i j : Fin n) : Continuous
      (fun s => (mapHomogeneous (L i) (U s)).val.2 (fun _ => j)) := by
    have hh : Continuous (fun s => (U s).val.2 (fun _ => j)) :=
      (continuous_apply _).comp (continuous_subtype_val.comp hc).snd
    exact ((L i).compLpL 2 volume).continuous.comp hh
  choose Q hQ using fun i => integer_graph_path hk (fun s => mapHomogeneous (L i) (U s))
    (w i) (((L i).compLpL 2 volume).continuous.comp v.continuous) (hg i) (ht i)
  exact ⟨⟨fun s i => Q i s,continuous_pi fun i => (Q i).continuous⟩,
    fun s i => (hQ i s).trans (he i s)⟩
end
end EAS.HomogeneousEmbedding
#print axioms EAS.HomogeneousEmbedding.vector_integer_path
