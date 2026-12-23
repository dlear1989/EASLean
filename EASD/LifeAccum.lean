import EASD.LifeIntegral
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

theorem compare_accum {f d g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : Continuous g) (hd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt f (d s) s)
    (hb : ∀ s ∈ Ioo (0:ℝ) T, d s ≤ g s) (j : t ∈ Icc (0:ℝ) T) :
    f t ≤ f 0 + accum g t := by
  have he (s) (h : s ∈ Ioo (0:ℝ) T) :=
    (hd s h).sub (accum_dt hg s)
  have ha : AntitoneOn (fun s => f s - accum g s) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hf.sub (accum_cont hg).continuousOn) ?_ ?_
    · rw [interior_Icc]
      exact fun s h => (he s h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s h
      change deriv (f - accum g) s ≤ 0
      rw [(he s h).deriv]
      exact sub_nonpos.mpr (hb s h)
  have hx := ha (left_mem_Icc.mpr (j.1.trans j.2)) j j.1
  simpa [accum] using (sub_le_iff_le_add.mp hx)

theorem accum_limit {g : ℝ → ℝ} {f : ℝ → ℝ} (F : ℕ → ℝ → ℝ)
    (he : ∀ i, ∀ t ∈ Icc (0:ℝ) T, F i t ≤ F i 0 + accum g t)
    (hl : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (f t))) :
    ∀ t ∈ Icc (0:ℝ) T, f t ≤ f 0 + accum g t :=
  fun t j => le_of_tendsto_of_tendsto (hl t) ((hl 0).add_const _) (Eventually.of_forall fun i => he i t j)

end
end EAS.Mild
#print axioms EAS.Mild.compare_accum
#print axioms EAS.Mild.accum_limit

