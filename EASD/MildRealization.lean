import EASD.MildExactNorm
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






variable [NeZero n] {T ε σ : ℝ} (hk : (n : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < n)

def Realizes (p : Slab n k σ ε T) (u : Path (StateSpace n (k+1)) T) : Prop :=
  ∀ t : Icc (0:ℝ) T, p.U t.val = (u t).2 ∧ p.S t.val = densityHGraphCLM (u t).1 ∧
    p.r t.val = massClass (u t).1 ∧ p.g t.val = gradientClass (u t).1

theorem realizes_size {p : Slab n k σ ε T} {u : Path (StateSpace n (k+1)) T}
    (h : Realizes p u) (t : Icc (0:ℝ) T) :
    p.article t.val = initialSize (u t) := by
  obtain ⟨h1,h2,h3,h4⟩ := h t
  unfold Slab.article initialSize
  exact congr (congr (congr (congrArg articleSize h1) h2) h3) h4

def Viscous (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (hT : 0 ≤ T) (Z : StateSpace n (k+1)) (u : Path (StateSpace n (k+1)) T) :=
  (easKernel (Nat.succ_pos k) (orderBound hk) hs hd hε).Solves hT
    (freePath (orderBound hk) ε T Z) u

def ClassicalLift (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (hε : 0 < ε) (Z : StateSpace n (k+1)) : Prop :=
  ∀ T : ℝ, ∀ hT : 0 ≤ T, ∀ u, Viscous hk hs hd hε hT Z u →
    ∃ p : Slab n k σ ε T, Nonempty (Higher hk p) ∧ Realizes p u

theorem viscous_trace {hε : 0 < ε} {hT : 0 ≤ T} {Z : StateSpace n (k+1)}
    {u : Path (StateSpace n (k+1)) T} (hu : Viscous hk hs hd hε hT Z u) :
    u ⟨0,le_rfl,hT⟩ = Z :=
  ((easKernel (Nat.succ_pos k) (orderBound hk) hs hd hε).initial hT hu).trans
    (freePath_initial (orderBound hk) ε hT Z)

theorem lifted_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (Z : StateSpace n (k+1)),
      ClassicalLift hk hs hd hε Z → ∀ u, Viscous hk hs hd hε hT Z u →
      ∀ A : ℝ, initialSize Z ≤ A → ∀ t : Icc (0:ℝ) T, t.val ≤ 1/(2*C*A) → initialSize (u t) ≤ 2*A := by
  obtain ⟨C,hC,h⟩ := article_time hk hs hd
  refine ⟨C,hC,fun {ε T} hε hT Z hl u hu A ha t ht => ?_⟩
  obtain ⟨p,⟨q⟩,hp⟩ := hl T hT u hu
  have h0 : p.article 0 ≤ A := by
    have hh := realizes_size hp ⟨0,le_rfl,hT⟩
    rw [viscous_trace hk hs hd hu] at hh
    exact hh.trans_le ha
  rw [← realizes_size hp t]
  exact h hε.le p q A h0 t.val t.property ht

end
end EAS.Mild
#print axioms EAS.Mild.Realizes
#print axioms EAS.Mild.realizes_size
#print axioms EAS.Mild.Viscous
#print axioms EAS.Mild.ClassicalLift
#print axioms EAS.Mild.viscous_trace
#print axioms EAS.Mild.lifted_estimate