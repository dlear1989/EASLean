import EASD.AlignmentProduct
import EASD.HomogeneousUniformBridge
import PDE.Spaces.Sobolev.Compactness.Rellich.Translation

open MeasureTheory SobolevSpace.GraphSpace.Rellich EAS.HomogeneousEmbedding
open scoped ENNReal
namespace EAS.MixedSobolev
noncomputable section

variable {n k : ℕ}

set_option maxHeartbeats 650000 in
theorem shiftLp_top_continuous (u : Lp ℝ ∞ (volume : Measure (Point n)))
    (f : Point n → ℝ) (hf : UniformContinuous f) (he : (u : Point n → ℝ) =ᵐ[volume] f) :
    Continuous (fun y => shiftLp ∞ y u) := by
  have ha (y : Point n) : (shiftLp ∞ y u : Point n → ℝ) =ᵐ[volume] fun x => f (x+y) :=
    by
      have hm : MeasurePreserving (fun x : Point n => x+y) volume volume :=
        measurePreserving_add_right volume y
      have hu : (shiftLp ∞ y u : Point n → ℝ) =ᵐ[volume] fun x => u (x+y) :=
        Lp.coeFn_compMeasurePreserving u hm
      filter_upwards [hu, hm.quasiMeasurePreserving.ae he] with x hx h
      exact hx.trans h
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := hf (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun y z hy => ?_⟩
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_exponent_top]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [← ENNReal.toReal_ofReal (half_pos hε).le]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [Lp.coeFn_sub (shiftLp ∞ y u) (shiftLp ∞ z u), ha y, ha z] with x hx h1 h2
  rw [hx, Pi.sub_apply, h1, h2, ← dist_eq_norm]
  exact (hd (by simpa only [dist_add_left] using hy)).le

  exact Lp.aestronglyMeasurable _

theorem shiftGraph_continuous [NeZero n] (hk : (n : ℝ) < 2 * k)
    (U : VelocitySpace n k ℝ) : Continuous (fun y => shiftGraph y U) := by
  obtain ⟨f,hf,he⟩ := bounded_homogeneous_real_uniform hk U.val.1
    (fun j => U.val.2 (fun _ => j)) (fun j => by
      simpa only [List.ofFn_const] using (mem_graph_iff_weak U.val).mp U.property (fun _ => j))
  apply Continuous.subtype_mk
  apply Continuous.prodMk (shiftLp_top_continuous _ _ hf he)
  apply continuous_pi
  intro a
  exact continuous_const.compMeasurePreservingLp (continuous_translationContinuousMap (n := n))
    (fun y => measurePreserving_add_right volume y) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

end
end EAS.MixedSobolev
#print axioms EAS.MixedSobolev.shiftLp_top_continuous
#print axioms EAS.MixedSobolev.shiftGraph_continuous
