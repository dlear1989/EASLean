import EASD.MildCurves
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






theorem joint_of_classes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : ℝ → Lp F ∞ (volume : Measure (Pt n))) (b : ℝ → Pt n → F)
    (hv : Continuous V) (hb : ∀ t, Continuous (b t))
    (he : ∀ t, ⇑(V t) =ᵐ[volume] b t) : Continuous b.uncurry := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh (q : ℝ × Pt n) : ‖b.uncurry q - b.uncurry p‖ ≤
      ‖V q.1 - V p.1‖ + ‖b p.1 q.2 - b p.1 p.2‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (b p.1 q.2) _).trans
    apply add_le_add_left
    exact continuous_class_bound (V q.1 - V p.1) ((hb q.1).sub (hb p.1))
      ((Lp.coeFn_sub _ _).trans ((he q.1).sub (he p.1))) q.2
  apply squeeze_zero (fun q => norm_nonneg _) hh
  have hc : Continuous (fun q : ℝ × Pt n =>
      ‖V q.1 - V p.1‖ + ‖b p.1 q.2 - b p.1 p.2‖) :=
    ((hv.comp continuous_fst).sub continuous_const).norm.add
      (((hb p.1).comp continuous_snd).sub continuous_const).norm
  simpa using hc.tendsto p

variable [NeZero n] {T : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
include hk in
theorem curve_velocity (u : Path (StateSpace n (k+1)) T) :
    ∃ b : ℝ → Pt n → Pt n, Continuous b.uncurry ∧
      (∀ s, ContDiff ℝ 2 (b s)) ∧ ∀ s, ⇑(curve hT u s).2.val.1 =ᵐ[volume] b s := by
  have hm : (n : ℝ) / 2 + 1 < (k+1 : ℕ) := by push_cast; linarith
  choose b _ hb he using fun s => article_velocity_C2 hm (curve hT u s).2
  exact ⟨b,joint_of_classes (fun s => (curve hT u s).2.val.1) b
    (baseMap.continuous.comp (curve_continuous hT u).snd)
    (fun s => (hb s).continuous) he,hb,he⟩

end
end EAS.Mild
#print axioms EAS.Mild.joint_of_classes
#print axioms EAS.Mild.curve_velocity