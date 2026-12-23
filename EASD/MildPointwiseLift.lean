import EASD.MildTimeExtension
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v w : Path (StateSpace n ((k+1)+2)) T}

theorem field_eq_spatial (q : Spatial u) : field hT hk u = q.vel hT := by
  funext t
  let s := projIcc 0 T hT t
  have hh := (curve_velocity hT hk u).choose_spec
  exact Measure.eq_of_ae_eq ((hh.2.2 t).symm.trans (q.repV s))
    (hh.2.1 t).continuous (eval_spatial q.smoothV s).continuous

theorem pointwise_of_extension (Z : StateSpace n (k+1))
    (hu : Viscous hk hs hd hε hT (mollifyState μ hδ Z) u)
    (q : Spatial u) (R : Pt n × ℝ → ℝ) (hc : ContDiff ℝ 3 R)
    (he : ∀ t ∈ Icc (0:ℝ) T, (fun x => R (x,t)) = q.rho hT t) :
    Nonempty (Pointwise hT hk σ ε u) := by
  refine ⟨⟨R,hc,?_,?_,?_⟩⟩
  · intro t ht
    rw [he t ht]
    exact q.repR (projIcc 0 T hT t)
  · intro t ht x
    rw [field_eq_spatial hT hk q,he t (Ioo_subset_Icc_self ht)]
    apply (point_density hT (orderBound hk) (Nat.succ_pos k) hs hd hε μ hδ Z hu q ht x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact congrFun (he r (Ioo_subset_Icc_self hr)) x
  · intro t ht x
    rw [field_eq_spatial hT hk q,he t (Ioo_subset_Icc_self ht)]
    exact point_velocity hT (orderBound hk) (Nat.succ_pos k) hs hd hε μ hδ Z hu q ht x

theorem mollified_pointwise (Z : StateSpace n (k+1))
    (hu : Viscous hk hs hd hε hT (mollifyState μ hδ Z) u) :
    Nonempty (Pointwise hT hk σ ε u) := by
  have h := mollified_time_regular (orderBound hk) (Nat.succ_pos k) hs hd μ hε hδ Z hu 3
  let q := Classical.choice (spatial_of_orbit (orderBound hk) h.space)
  obtain ⟨R,hc,he⟩ := density_extension hT (orderBound hk) h q
  exact pointwise_of_extension hT hk hs hd hε μ hδ Z hu q R hc he

end
end EAS.Mild
#print axioms EAS.Mild.field_eq_spatial
#print axioms EAS.Mild.pointwise_of_extension
#print axioms EAS.Mild.mollified_pointwise

