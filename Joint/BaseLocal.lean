import BaseVector
import BasePath
import Joint436
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open EAS.HomogeneousEmbedding EAS.UniformTime
open scoped ENNReal Sobolev
namespace EAS.Mild
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {n k : ℕ} [NeZero n] {σ T : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (ht : (n:ℝ) < 2*σ)

include hk hs hd ht
/-- Strong continuity in the inhomogeneous velocity space for the same
classical solution on the whole closed interval. -/
theorem InteriorPath.velocity_H (c : InteriorPath σ Z T)
    (hi : MemLp (Z.2.val.1 : EAS.MixedSobolev.Point n → EAS.MixedSobolev.Point n) 2 volume) :
    ∃ Q : C(Icc (0:ℝ) T,Fin n → W^{k+2,2}(ℝ^n)), ∀ s i,
      baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i := by
  obtain ⟨v,hv⟩ := c.velocity_L2 hk hs hd ht hi
  exact vector_integer_path (k:=k+2) (by omega) (fun s => (c.W s).2)
    c.W.continuous.snd v (fun s => c.vel s) c.velocity hv

/-- The extra H^(m+1) assumption on encoded initial data propagates on
the uniform interval supplied by the existing local existence theorem. -/
theorem inhomogeneous_local :
    ∃ B : ℝ, 0 < B ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      ∀ Q₀ : Fin n → W^{k+2,2}(ℝ^n),
      (∀ i, baseRepresentative (Q₀ i) =ᵐ[volume] fun x => Z.2.val.1 x i) →
      let S := 1/(2*B*initialSize Z)
      ∃ c : InteriorPath σ Z S, ∃ Q : C(Icc (0:ℝ) S,Fin n → W^{k+2,2}(ℝ^n)), ∀ s i,
        baseRepresentative (Q s i) =ᵐ[volume] fun x => c.vel s x i := by
  obtain ⟨B,hB,h⟩ := interior_local_to_maximal hk hs hd
  refine ⟨B,hB,fun Z hp Q₀ hQ => ?_⟩
  obtain ⟨c⟩ := (h Z hp).1
  refine ⟨c,c.velocity_H hk hs hd ht ?_⟩
  apply memLp_piLp_iff.mpr
  intro i
  exact (Lp.memLp (wholeSpaceL2Equiv ((Q₀ i).val (baseIndex n (k+2))))).ae_eq
    ((wholeSpaceL2Equiv_ae _).trans (hQ i))
end
end EAS.Mild
#print axioms EAS.Mild.InteriorPath.velocity_H
#print axioms EAS.Mild.inhomogeneous_local
