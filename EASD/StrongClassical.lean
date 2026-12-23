import EASD.StrongClosedEuler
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

structure ClassicalEuler (σ : ℝ) (Z : StateSpace n (k+1)) (T : ℝ) where
  positive : 0 < T
  W : Path (StateSpace n (k+1)) T
  rho : ℝ → Pt n → ℝ
  vel : ℝ → Pt n → Pt n
  initial : W ⟨0,left_mem_Icc.mpr positive.le⟩ = Z
  density : ∀ t : Icc (0:ℝ) T, ⇑(massClass (W t).1) =ᵐ[volume] rho t
  velocity : ∀ t : Icc (0:ℝ) T, ⇑(W t).2.val.1 =ᵐ[volume] vel t
  spaceR : ∀ t, ContDiff ℝ 1 (rho t)
  spaceV : ∀ t, ContDiff ℝ 2 (vel t)
  jointR : ∀ a : List (Fin n), a.length ≤ 1 →
    Continuous (Function.uncurry fun t => iteratedPartialDeriv a (rho t))
  jointV : ∀ a : List (Fin n), a.length ≤ 2 →
    Continuous (Function.uncurry fun t => iteratedPartialDeriv a (vel t))
  rateR : Continuous (rhoRate rho vel).uncurry
  rateV : Continuous (velRate σ rho vel).uncurry
  equations : ClosedEuler σ T rho vel
  sign : ∀ t ∈ Icc (0:ℝ) T, ∀ x, 0 ≤ rho t x
  mass : ∀ t ∈ Icc (0:ℝ) T, (∫ x, rho t x) = ‖massClass Z.1‖
  speed : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖vel t x‖ ≤ ‖Z.2.val.1‖
  bound : ∀ s, ‖W s‖ ≤ limitCap Z

theorem BoundedLimit.classical (hp : NonnegativeData Z) (w : BoundedLimit p) :
    Nonempty (ClassicalEuler σ Z b.T) := by
  obtain ⟨_,_,_,hm⟩ := p.global_mass hp
  refine ⟨⟨b.ht,⟨w.W,w.strong_cont hp⟩,liftSlab b.ht.le p.rho,liftSlab b.ht.le p.velocity,
    w.initial hp,?_,?_,?_,?_,?_,?_,p.rhoRate_cont,p.velRate_cont hp,p.euler_closed hp,
    ?_,?_,?_,w.bound⟩⟩
  · intro s
    unfold liftSlab slabAt
    rw [projIcc_val]
    exact w.density s
  · intro s
    unfold liftSlab slabAt
    rw [projIcc_val]
    exact w.velocity s
  · exact fun t => p.density_limit.regular (projIcc 0 b.T b.ht.le t)
  · exact fun t => p.regular_velocity (projIcc 0 b.T b.ht.le t)
  · exact fun a ha => lift_cont b.ht.le (p.density_limit.joint a ha)
  · exact fun a ha => lift_cont b.ht.le (p.joint_v a ha).cont
  · exact fun t _ => (hm (projIcc 0 b.T b.ht.le t)).2.1
  · exact fun t _ => (hm (projIcc 0 b.T b.ht.le t)).2.2.2.2
  · exact fun t _ => p.speed_bound hp (projIcc 0 b.T b.ht.le t)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.classical

