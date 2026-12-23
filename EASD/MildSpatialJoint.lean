import EASD.MildSpatial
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

variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Pt n → Path F T}

theorem eval_spatial (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : Icc (0:ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f x s) :=
  (ContinuousMap.evalCLM ℝ (M := F) s).contDiff.comp hf

theorem eval_partials (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : Icc (0:ℝ) T)
    (α : List (Fin n)) :
    iteratedPartialDeriv α (fun x => f x s) = fun x => iteratedPartialDeriv α f x s := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    funext x
    simp only [iteratedPartialDeriv,ih,PDE.partialDeriv]
    have hd := ((contDiff_top_iteratedPartialDeriv hf α).differentiable
      (by simp) x).hasFDerivAt
    exact congrArg (fun L : Pt n →L[ℝ] F => L (EuclideanSpace.single i 1))
      (((ContinuousMap.evalCLM ℝ s).comp_hasFDerivAt hd).fderiv)

theorem joint_partials (hf : ContDiff ℝ (⊤ : ℕ∞) f) (α : List (Fin n)) :
    Continuous (fun z : Pt n × Icc (0:ℝ) T =>
      iteratedPartialDeriv α (fun x => f x z.2) z.1) := by
  simp_rw [eval_partials hf]
  exact ((contDiff_top_iteratedPartialDeriv hf α).continuous.comp continuous_fst).eval continuous_snd

variable {u : Path (StateSpace n k) T}
theorem Spatial.joint (q : Spatial u) (α : List (Fin n)) :
    Continuous (fun z : Pt n × Icc (0:ℝ) T =>
      iteratedPartialDeriv α (fun x => q.R x z.2) z.1) ∧
    Continuous (fun z : Pt n × Icc (0:ℝ) T =>
      iteratedPartialDeriv α (fun x => q.V x z.2) z.1) :=
  ⟨joint_partials q.smoothR α,joint_partials q.smoothV α⟩

end
end EAS.Mild
#print axioms EAS.Mild.eval_spatial
#print axioms EAS.Mild.eval_partials
#print axioms EAS.Mild.joint_partials
#print axioms EAS.Mild.Spatial.joint