import EASD.StrongDiffControl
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
set_option maxHeartbeats 350000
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

def rhoRate (r : ℝ → Pt n → ℝ) (v : ℝ → Pt n → Pt n) (t : ℝ) :=
  driftR (r t) (v t)

def velRate (σ : ℝ) (r : ℝ → Pt n → ℝ) (v : ℝ → Pt n → Pt n) (t : ℝ) (x : Pt n) :=
  -fderiv ℝ (v t) x (v t x) + physicalAlignment σ (r t) (v t) x

structure ClosedEuler (σ T : ℝ) (r : ℝ → Pt n → ℝ) (v : ℝ → Pt n → Pt n) : Prop where
  density : ∀ t ∈ Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun s => r s x)
    (rhoRate r v t x) (Icc 0 T) t
  velocity : ∀ t ∈ Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun s => v s x)
    (velRate σ r v t x) (Icc 0 T) t

theorem LocalExtraction.rhoRate_cont : Continuous
    (rhoRate (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity)).uncurry := by
  have he : rhoRate (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity) =
      liftSlab b.ht.le (transportR p.rho p.velocity) := by
    funext t x
    rw [rhoRate,driftR,fderiv_apply_eq_sum_smul_partialDeriv]
    rfl
  rw [he]
  exact lift_cont b.ht.le p.transport_limit.cont

theorem LocalExtraction.velRate_cont (hp : NonnegativeData Z) : Continuous
    (velRate σ (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity)).uncurry :=
  lift_cont b.ht.le (p.acceleration_cont hp)

omit [NeZero n] in
theorem time_slice {X : Type*} [TopologicalSpace X] {f : ℝ → Pt n → X}
    (h : Continuous f.uncurry) (x : Pt n) : Continuous (fun t => f t x) :=
  h.comp (show Continuous (fun t : ℝ => (t,x)) from continuous_id.prodMk continuous_const)

omit [NeZero n] in
theorem EulerEquations.closed {r : ℝ → Pt n → ℝ} {v : ℝ → Pt n → Pt n}
    (h : EulerEquations σ T r v) (hr : Continuous r.uncurry) (hv : Continuous v.uncurry)
    (hd : Continuous (rhoRate r v).uncurry) (hf : Continuous (velRate σ r v).uncurry) :
    ClosedEuler σ T r v := by
  constructor
  · intro t ht x
    exact closed_rate (fun s => r s x) (fun s => rhoRate r v s x)
      (time_slice hr x)
      (time_slice hd x) (fun s hs => h.density s hs x) ht
  · intro t ht x
    exact closed_rate (fun s => v s x) (fun s => velRate σ r v s x)
      (time_slice hv x)
      (time_slice hf x) (fun s hs => h.velocity s hs x) ht

theorem LocalExtraction.euler_closed (hp : NonnegativeData Z) :
    ClosedEuler σ b.T (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity) :=
  (p.euler hp).closed (lift_cont b.ht.le (show Continuous p.rho from p.density_limit.joint [] (by simp)))
    (lift_cont b.ht.le p.cont_velocity) p.rhoRate_cont (p.velRate_cont hp)

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.rhoRate_cont
#print axioms EAS.Mild.LocalExtraction.velRate_cont
#print axioms EAS.Mild.LocalExtraction.euler_closed
#print axioms EAS.Mild.EulerEquations.closed
#print axioms EAS.Mild.time_slice

