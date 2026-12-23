import EASD.MildVolterra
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]


omit [CompleteSpace X] in
theorem joint_contract (A : ℝ → X →L[ℝ] X) (hc : ∀ z, Continuous fun r => A r z)
    (hb : ∀ z r, ‖A r z‖ ≤ ‖z‖) : Continuous fun z : ℝ × X => A z.1 z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh (q : ℝ × X) : ‖A q.1 q.2 - A p.1 p.2‖ ≤
      ‖q.2 - p.2‖ + ‖A q.1 p.2 - A p.1 p.2‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A q.1 p.2) _).trans
    rw [← map_sub]
    exact add_le_add_left (hb _ _) _
  apply squeeze_zero (fun q => norm_nonneg _) hh
  have hu : Continuous (fun q : ℝ × X =>
      ‖q.2 - p.2‖ + ‖A q.1 p.2 - A p.1 p.2‖) :=
    (continuous_snd.sub continuous_const).norm.add
      (((hc p.2).comp continuous_fst).sub continuous_const).norm
  simpa using hu.tendsto p

theorem linear_duhamel (A : ℝ → X →L[ℝ] X)
    (hA : Continuous fun z : ℝ × X => A z.1 z.2) (h0 : ∀ z, A 0 z = z)
    {v w : ℝ → X} (hv : Continuous v) (hw : Continuous w)
    (he : ∀ s r, 0 < r → HasDerivAt (fun a => A a (v s)) (A r (w s)) r)
    {ε : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, A (ε * (r-s)) (v s))
      (v t + ∫ s in (0:ℝ)..t, ε • A (ε * (t-s)) (w s)) t := by
  have hh (u : ℝ → X) (hu : Continuous u) :
      Continuous (fun p : ℝ × ℝ => A (ε * (p.1-p.2)) (u p.2)) :=
    hA.comp ((continuous_const.mul (continuous_fst.sub continuous_snd)).prodMk
      (hu.comp continuous_snd))
  apply volterra_deriv (f := fun r s => A (ε * (r-s)) (v s))
    (g := fun r s => ε • A (ε * (r-s)) (w s)) (hh v hv)
    (continuous_const.smul (hh w hw)) hv _ ht
  intro s r hsr
  have hd (a : ℝ) (ha : a ∈ Ioo s r) :
      HasDerivAt (fun b => A (ε * (b-s)) (v s)) (ε • A (ε * (a-s)) (w s)) a := by
    have hu : HasDerivAt (fun b => ε * (b-s)) ε a := by
      simpa using ((hasDerivAt_id' a).sub_const s).const_mul ε
    exact (he s _ (mul_pos hε (sub_pos.mpr ha.1))).scomp a hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsr
    ((hh v hv).comp (continuous_id.prodMk continuous_const)).continuousOn hd
    ((continuous_const.smul ((hh w hw).comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)]
  simp [h0]

end
end EAS.Mild
#print axioms EAS.Mild.joint_contract
#print axioms EAS.Mild.linear_duhamel