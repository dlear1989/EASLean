import EASD.MildMixedTime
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

def TimeReg (hT : 0 ≤ T) : ℕ → Path (StateSpace n k) T → Prop
  | 0, u => ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)
  | m+1, u => ContDiff ℝ (⊤ : ℕ∞) (shiftPath u) ∧
      ∃ v, TimeReg hT m v ∧ PathD hT u v

variable {hT : 0 ≤ T}

theorem TimeReg.space (h : TimeReg hT m u) : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u) := by
  cases m with
  | zero => exact h
  | succ => exact h.1

theorem TimeReg.lower (h : TimeReg hT (m+1) u) : TimeReg hT m u := by
  induction m generalizing u with
  | zero => exact h.space
  | succ m ih =>
    obtain ⟨v,hv,hd⟩ := h.2
    exact ⟨h.space,v,ih hv,hd⟩

theorem TimeReg.partial (h : TimeReg hT m u) (α : List (Fin n)) :
    TimeReg hT m (derivativePath u α) := by
  induction m generalizing u with
  | zero => exact derivative_orbit h.space α
  | succ m ih =>
    obtain ⟨v,hv,hd⟩ := h.2
    exact ⟨derivative_orbit h.space α,derivativePath v α,ih hv,
      pathD_partial hT h.space hv.space hd α⟩

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ → X} {x y : X}

theorem rate_add (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) :
    HasDerivAt (fun s => f s + g s) (x+y) t := hf.add hg

theorem rate_smul (c : ℝ) (hf : HasDerivAt f x t) :
    HasDerivAt (fun s => c • f s) (c • x) t := hf.const_smul c

theorem rate_product (B : X →L[ℝ] X →L[ℝ] X) (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) :
    HasDerivAt (fun s => B (f s) (g s)) (B x (g t) + B (f t) y) t := by
  have hh := (B.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg
  simpa only [add_comm,Function.comp_def] using hh
end

end
end EAS.Mild
#print axioms EAS.Mild.TimeReg
#print axioms EAS.Mild.TimeReg.space
#print axioms EAS.Mild.TimeReg.lower
#print axioms EAS.Mild.TimeReg.partial
#print axioms EAS.Mild.rate_add
#print axioms EAS.Mild.rate_smul
#print axioms EAS.Mild.rate_product

