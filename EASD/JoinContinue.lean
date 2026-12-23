import EASD.JoinSign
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

variable {S s σ : ℝ} {Z Y : StateSpace n (k+1)}
    {c : EulerPath σ Z T} {b : EulerPath σ Y S}

def EulerPath.Extends (c : EulerPath σ Z T) (d : EulerPath σ Z S) :=
  ∃ h : T < S, ∀ r : ℝ, ∀ j : r ∈ Icc (0:ℝ) T,
    d.W ⟨r,j.1,j.2.trans h.le⟩ = c.W ⟨r,j⟩ ∧ d.rho r = c.rho r ∧ d.vel r = c.vel r

theorem extend_uniform [NeZero n] (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n) (A : ℝ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {Z : StateSpace n (k+1)} {T : ℝ} (c : EulerPath σ Z T),
      c.Nonnegative → ∀ a : Icc (0:ℝ) T, (a:ℝ) < T → initialSize (c.W a) ≤ A →
      T < (a:ℝ)+τ → ∃ U : ℝ, (a:ℝ)+τ ≤ U ∧ ∃ d : EulerPath σ Z U,
        c.Extends d ∧ d.Nonnegative := by
  obtain ⟨τ,hτ,h⟩ := local_classical_uniform hk hs hd A hA
  refine ⟨τ,hτ,?_⟩
  intro Z T c hc a ha hb ht
  obtain ⟨S,hS,⟨b⟩⟩ := h (c.W a) (hc.data a) hb
  have he := add_le_add_right hS (a:ℝ)
  have ho := overlap_of_restart (c:=c) hk hs hd a ha b.asPath (ht.trans_le he)
  exact ⟨_,he,ho.glue,⟨ho.after,ho.old⟩,ho.nonnegative hc b.sign⟩

end
end EAS.Mild
#print axioms EAS.Mild.extend_uniform

