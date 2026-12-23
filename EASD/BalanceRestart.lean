import EASD.MomentumScalar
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

include hk hs hd
theorem EulerPath.classical_induction (c : EulerPath σ Z T) (hp : NonnegativeData Z)
    (P : ℝ → (Pt n → ℝ) → (Pt n → Pt n) → Prop) (h0 : P 0 (c.rho 0) (c.vel 0))
    (hstep : ∀ a : Icc (0:ℝ) T, ∀ {S : ℝ} (b : ClassicalEuler σ (c.W a) S),
      P a (b.rho 0) (b.vel 0) → ∀ r ∈ Icc (0:ℝ) S, P (a+r) (b.rho r) (b.vel r))
    (j : t ∈ Icc (0:ℝ) T) : P t (c.rho t) (c.vel t) := by
  obtain ⟨A,hA,hb⟩ := c.size_bound
  obtain ⟨τ,hτ,h⟩ := local_classical_uniform hk hs hd A hA
  let Q := fun s => P s (c.rho s) (c.vel s)
  have step (a z : ℝ) (ha : 0 ≤ a) (haz : a < z) (hz : z ≤ T)
      (hm : τ⁻¹*(z-a) ≤ 1/2) (hi : Q a) : Q z := by
    let i : Icc (0:ℝ) T := ⟨a,ha,haz.le.trans hz⟩
    let u : Icc (0:ℝ) T := ⟨z,ha.trans haz.le,hz⟩
    obtain ⟨S,hS,⟨b⟩⟩ := h _ (c.propagate hk hs hd hp i).1 (hb i)
    have hj : z-a ∈ Icc (0:ℝ) S := by
      rw [inv_mul_le_iff₀ hτ] at hm
      exact ⟨sub_nonneg.mpr haz.le,by linarith⟩
    have hi' := (c.same_at b.asPath i _).mp b.asPath.initial.symm
    have hu := (c.restart_eq hk hs hd i u b hj).2
    change P i (c.rho i) (c.vel i) at hi
    rw [hi'.1,hi'.2] at hi
    change P u (c.rho u) (c.vel u)
    rw [hu.1,hu.2]
    simpa only [add_sub_cancel] using hstep i b hi (u-i) hj
  exact short_to_global _ T step h0 t j

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.classical_induction

