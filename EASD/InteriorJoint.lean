import EASD.InteriorGradient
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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open scoped BoundedContinuousFunction
variable (c : InteriorPath σ Z T)

omit [NeZero n] in
theorem pinned_joint {E : Type*} [NormedAddCommGroup E] {F : ℝ → Pt n → E}
    (hT : 0 ≤ T) (hp : ∀ s, F (pin hT s) = F s)
    (hb : ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ E), Continuous f ∧ ∀ s, ⇑(f s) = F s) :
    Continuous F.uncurry := by
  obtain ⟨f,h,e⟩ := hb
  have hh : Continuous (fun p : ℝ × Pt n => f (projIcc 0 T hT p.1) p.2) :=
    continuous_eval.comp ((h.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  apply hh.congr
  intro p
  exact congrFun ((e _).trans (hp p.1)) p.2

omit [NeZero n] in
theorem InteriorPath.pin_fields (s : ℝ) :
    c.R (pin c.positive.le s) = c.R s ∧ c.V (pin c.positive.le s) = c.V s := by
  have h : pin c.positive.le s ∈ Icc (0:ℝ) T := (projIcc 0 T c.positive.le s).property
  unfold InteriorPath.R InteriorPath.V
  rw [pin_eq c.positive.le h]
  exact ⟨rfl,rfl⟩

include hk
theorem InteriorPath.joint :
    Continuous c.R.uncurry ∧ Continuous c.V.uncurry ∧
    Continuous (fun p : ℝ × Pt n => fderiv ℝ (c.R p.1) p.2) ∧
    Continuous (fun p : ℝ × Pt n => fderiv ℝ (c.V p.1) p.2) := by
  refine ⟨pinned_joint c.positive.le (fun s => (c.pin_fields s).1) ?_,
    pinned_joint c.positive.le (fun s => (c.pin_fields s).2) ?_,
    pinned_joint (F:=fun s => fderiv ℝ (c.R s)) c.positive.le
      (fun s => congrArg (fderiv ℝ) (c.pin_fields s).1) (c.bounded_drho hk),
    pinned_joint (F:=fun s => fderiv ℝ (c.V s)) c.positive.le
      (fun s => congrArg (fderiv ℝ) (c.pin_fields s).2) (c.bounded_dvel hk)⟩
  · refine bounded_of_lp (fun s => (c.reg s).1.continuous)
      ((sobolevBoundedBaseCLM (orderBound hk)).continuous.comp
        (densityHGraphCLM.continuous.comp c.W.continuous.fst)) ?_
    exact fun s => (sobolevBoundedBaseCLM_ae (orderBound hk) _).trans
      ((mass_base (c.W s).1).symm.trans (c.reps s).1)
  · exact bounded_of_lp (fun s => (c.reg s).2.continuous)
      (baseMap.continuous.comp c.W.continuous.snd) (fun s => (c.reps s).2)

end
end EAS.Mild
#print axioms EAS.Mild.pinned_joint
#print axioms EAS.Mild.InteriorPath.pin_fields
#print axioms EAS.Mild.InteriorPath.joint

