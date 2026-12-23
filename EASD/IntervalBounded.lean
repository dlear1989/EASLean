import EASD.IntervalModel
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

open scoped BoundedContinuousFunction

theorem bounded_path {X Y E D : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedAddCommGroup D]
    {F : Y → X → E} {W : Y → D} {A : ℝ} (hw : Continuous W)
    (hc : ∀ s, Continuous (F s)) (hb : ∀ s, ∃ B, ∀ x, ‖F s x‖ ≤ B)
    (hl : ∀ t s x, ‖F t x - F s x‖ ≤ A*‖W t - W s‖) :
    ∃ f : Y → (X →ᵇ E), Continuous f ∧ ∀ s, ⇑(f s) = F s := by
  choose B hB using hb
  let f := fun s => BoundedContinuousFunction.ofNormedAddCommGroup (F s) (hc s) (B s) (hB s)
  refine ⟨f,?_,fun _ => rfl⟩
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun t => A*‖W t - W s‖) (𝓝 s) (𝓝 0) := by
    simpa using (hw.continuousAt (x:=s)).tendsto.sub_const (W s) |>.norm.const_mul A
  exact squeeze_zero (fun t => norm_nonneg _)
    (fun t => BoundedContinuousFunction.norm_le_of_nonempty.mpr (hl t s)) he

variable {σ : ℝ} {Z : StateSpace n (k+1)}
theorem EulerPath.mass_cont (c : EulerPath σ Z T) (s : Icc (0:ℝ) T) :
    Tendsto (fun r : Icc (0:ℝ) T => ∫ y, |c.rho r y - c.rho s y|) (𝓝 s) (𝓝 0) := by
  let W := fun r => massClass (c.W r).1
  have hc : Continuous W := massMap.continuous.comp c.W.continuous.fst
  have h (r : Icc (0:ℝ) T) : (∫ y, |c.rho r y - c.rho s y|) = ‖W r - W s‖ :=
    (density_L1_representative _ _ ((Lp.coeFn_sub (W r) (W s)).trans
      ((c.density r).sub (c.density s)))).2
  simp_rw [h]
  simpa using ((hc.tendsto s).sub_const (W s)).norm

end
end EAS.Mild
#print axioms EAS.Mild.bounded_path
#print axioms EAS.Mild.EulerPath.mass_cont

