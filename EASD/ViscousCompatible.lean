import EASD.PicardJoint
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



abbrev BaseSpace (n : ℕ) := HeatLp n 1 ℝ × HeatLp n ∞ (Pt n)

def observe (n k : ℕ) : StateSpace n k →L[ℝ] BaseSpace n :=
  massMap.prodMap baseMap

theorem observe_apply (Z : StateSpace n k) :
    observe n k Z = (massClass Z.1,Z.2.val.1) := rfl

variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
theorem free_related {Z : StateSpace n k} {W : StateSpace n m}
    (h : observe n k Z = observe n m W) (ε T : ℝ) :
    ∀ t, observe n k (freePath hk ε T Z t) = observe n m (freePath hm ε T W t) := by
  rw [observe_apply,observe_apply,Prod.mk.injEq] at h
  intro t
  rw [observe_apply,observe_apply]
  change (massClass (freeDensity Z.1 (ε*t.val)),(freeVelocity Z.2 (ε*t.val)).val.1) =
    (massClass (freeDensity W.1 (ε*t.val)),(freeVelocity W.2 (ε*t.val)).val.1)
  by_cases ht : 0 < ε*t.val
  · simp only [freeDensity,freeVelocity,dite_eq_left ht]
    apply Prod.ext
    · apply Lp.ext
      have hh := densityHeat_base ht Z.1
      rw [h.1] at hh
      exact hh.trans (densityHeat_base ht W.1).symm
    · apply Lp.ext
      have hh := velocityHeat_base ht Z.2
      rw [h.2] at hh
      exact hh.trans (velocityHeat_base ht W.2).symm
  simp only [freeDensity,freeVelocity,dite_eq_right ht,Prod.mk.injEq]
  exact h

variable {σ ε : ℝ}
def easKernel (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε) :=
  mixedKernel hk0 hk hs hd (advected hk (advectionLift hk (advection_regular hk))) hε


def physicalStep (σ t : ℝ) (u : Pt n → Pt n) (X Y : BaseSpace n) : Prop :=
  ⇑Y.1 =ᵐ[volume] -(fun x => ∑ i : Fin n, PDE.partialDeriv i
    (gaussianFlow t (fun y => X.1 y • X.2 y)) x i) ∧
  ⇑Y.2 =ᵐ[volume] gaussianFlow t (physicalAlignment σ X.1 X.2) -
    gaussianFlow t (vectorAdvection X.2 u)

omit [NeZero n] in
theorem step_unique {u : Pt n → Pt n} {X X' Y Y' : BaseSpace n}
    (h : X = X') (a : physicalStep σ t u X Y) (b : physicalStep σ t u X' Y') : Y = Y' := by
  subst X'
  exact Prod.ext (Lp.ext (a.1.trans b.1.symm)) (Lp.ext (a.2.trans b.2.symm))

theorem step_observed (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) (Z : StateSpace n k) (u : Pt n → Pt n) (hu : ContDiff ℝ 1 u)
    (he : ⇑Z.2.val.1 =ᵐ[volume] u) :
    physicalStep σ (ε*r) u (observe n k Z)
      (observe n k ((easKernel hk0 hk hs hd hε).op r Z Z)) :=
  viscous_integrand hk hk0 hs hd hε hr Z u hu he

def regularBase (X : BaseSpace n) : Prop :=
  ∃ u : Pt n → Pt n, ContDiff ℝ 1 u ∧ ⇑X.2 =ᵐ[volume] u

theorem regular_observe (Z : StateSpace n k) (hk : (n : ℝ) < 2 * k) :
    regularBase (observe n k Z) := by
  obtain ⟨u,_,hu,he⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) Z.2
  exact ⟨u,by simpa using hu,he⟩

omit [NeZero n] in
theorem step_compare {X X' Y Y' : BaseSpace n}
    (h : X = X') (hr : regularBase X)
    (a : ∀ u, ContDiff ℝ 1 u → ⇑X.2 =ᵐ[volume] u → physicalStep σ t u X Y)
    (b : ∀ u, ContDiff ℝ 1 u → ⇑X'.2 =ᵐ[volume] u → physicalStep σ t u X' Y') :
    Y = Y' := by
  obtain ⟨u,hu,he⟩ := hr
  exact step_unique h (a u hu he) (b u hu (by rw [← h]; exact he))

theorem eas_compatible (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε) :
    ∀ r : ℝ, 0 < r → ∀ Z W, observe n k Z = observe n m W →
      observe n k ((easKernel hk0 hk hs hd hε).op r Z Z) =
        observe n m ((easKernel hm0 hm hs hd hε).op r W W) :=
  fun _ hr Z W h => step_compare h (regular_observe Z hk)
    (step_observed hk hk0 hs hd hε hr Z) (step_observed hm hm0 hs hd hε hr W)

end
end EAS.Mild
#print axioms EAS.Mild.observe
#print axioms EAS.Mild.observe_apply
#print axioms EAS.Mild.free_related
#print axioms EAS.Mild.easKernel
#print axioms EAS.Mild.physicalStep
#print axioms EAS.Mild.step_unique
#print axioms EAS.Mild.step_observed
#print axioms EAS.Mild.regularBase
#print axioms EAS.Mild.regular_observe
#print axioms EAS.Mild.step_compare
#print axioms EAS.Mild.eas_compatible