import EASD.MildClassicalTerms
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


open scoped Laplacian

theorem point_density (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (q : Spatial u) (ht : t ∈ Ioo (0:ℝ) T) (x : Pt n) :
    HasDerivAt (fun s => q.rho hT s x)
      (densityScalarEvolution ε (q.rho hT t) (q.vel hT t) (PDE.divergence (q.vel hT t)) x) t := by
  let s := projIcc 0 T hT t
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  obtain ⟨L,hL⟩ := density_point hk
  have hr := eval_spatial q.smoothR s
  have hb := eval_spatial q.smoothV s
  have hh : Continuous fun x => -(∑ i : Fin n,
      PDE.partialDeriv i (fun y => q.R y s * q.V y s i) x) := by
    apply Continuous.neg
    refine continuous_finsetSum (f := fun i : Fin n => PDE.partialDeriv i (fun y => q.R y s * q.V y s i)) Finset.univ ?_
    intro i _
    exact (contDiff_top_iteratedPartialDeriv
      (hr.mul ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).contDiff.comp hb)) [i]).continuous
  have hd' := observed_time hk L (fun X => massClass X.1) hL (curve hT u)
    (easSource hk0 hk hs hd μ u s) (mollified_strong hT hk hk0 hs hd hε μ hδ Z hu ht)
    (smooth_at_time hc s) (q.rho hT) _
    (fun r => (eval_spatial q.smoothR (projIcc 0 T hT r)).continuous)
    (fun r => q.repR (projIcc 0 T hT r)) hh (densitySource_ae hk hc q s) x
  have hf : ContDiff ℝ (⊤ : ℕ∞) (q.rho hT t) := hr
  have hv : ContDiff ℝ (⊤ : ℕ∞) (q.vel hT t) := hb
  rw [← flux_classical hf hv]
  exact hd'

theorem point_velocity (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (q : Spatial u) (ht : t ∈ Ioo (0:ℝ) T) (x : Pt n) :
    HasDerivAt (fun s => q.vel hT s x)
      (ε • Δ (q.vel hT t) x - fderiv ℝ (q.vel hT t) x (q.vel hT t x) +
        physicalAlignment σ (q.rho hT t) (q.vel hT t) x) t := by
  let s := projIcc 0 T hT t
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  obtain ⟨L,hL⟩ := velocity_point hk
  have hr := eval_spatial q.smoothR s
  have hb : ContDiff ℝ (⊤ : ℕ∞) (q.vel hT t) := eval_spatial q.smoothV s
  have hh := (alignment_continuous hk hs hd (u s) hr.continuous (q.repR s)
    hb.continuous (q.repV s)).sub (vectorAdvection_smooth _ _ hb hb).continuous
  rw [← transport_classical hb]
  exact observed_time hk L (fun X => X.2.val.1) hL (curve hT u)
    (easSource hk0 hk hs hd μ u s) (mollified_strong hT hk hk0 hs hd hε μ hδ Z hu ht)
    (smooth_at_time hc s) (q.vel hT) _
    (fun r => (eval_spatial q.smoothV (projIcc 0 T hT r)).continuous)
    (fun r => q.repV (projIcc 0 T hT r)) hh (velocity_source_rep hk hk0 hs hd μ hc q s) x

end
end EAS.Mild
#print axioms EAS.Mild.point_density
#print axioms EAS.Mild.point_velocity

