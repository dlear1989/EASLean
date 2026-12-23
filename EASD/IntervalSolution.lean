import EASD.IntervalScalar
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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

include hk hs hd
theorem EulerPath.interval_solution :
    ∃ b : ClassicalInterval.Solution d T c.positive.le σ, c.Matches b.fields := by
  obtain ⟨f,h⟩ := c.interval_fields hk
  refine ⟨⟨f,?_,?_⟩,h⟩
  · intro s j x
    have a := Ioo_subset_Icc_self j
    obtain ⟨hr,hv,hp,hg,_⟩ := h ⟨s,a⟩
    have he := (c.equations.density s a x).hasDerivAt (Icc_mem_nhds j.1 j.2)
    unfold ClassicalDensitySource.source
    simp only [mirror_extend c.positive.le _ a,hr,hv,hp,hg]
    unfold rhoRate driftR at he
    rw [density_divergence_eq_trace _ _ ((c.spaceV s).differentiable (by norm_num) x),
      densityTraceCLM_apply] at he
    apply he.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with z hz
    rw [mirror_extend _ _ hz,(h ⟨z,hz⟩).1]
  · intro s j x i
    have a := Ioo_subset_Icc_self j
    obtain ⟨hr,hv,_,hg,_⟩ := h ⟨s,a⟩
    let l : OriginSpace d →L[ℝ] ℝ := EuclideanSpace.proj i
    have he := l.hasFDerivAt.comp_hasDerivAt s
      ((c.equations.velocity s a x).hasDerivAt (Icc_mem_nhds j.1 j.2))
    have ev : ⇑(AlignmentTime.component i (f.velocity ⟨s,a⟩)) = fun y => c.vel s y i := by
      change (fun y => (f.velocity ⟨s,a⟩ y) i) = _
      rw [hv]
    simp only [mirror_extend c.positive.le _ a,hr,ev,hg,hv]
    rw [← c.scalar_force hk hs hd i a x]
    unfold velRate at he
    rw [map_add,map_neg,neg_add_eq_sub] at he
    apply he.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds j.1 j.2] with z hz
    rw [mirror_extend _ _ hz,(h ⟨z,hz⟩).2.1]
    rfl

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.interval_solution

