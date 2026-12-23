import EASD.ViscousWeakLimit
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

theorem LocalExtraction.density_equation (x : Pt n) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (fun s => liftSlab b.ht.le p.rho s x)
      (liftSlab b.ht.le (transportR p.rho p.velocity) t x) t :=
  primitive_test _ _ (lift_cont b.ht.le (p.density_limit.joint [] (by simp)))
    (lift_cont b.ht.le p.transport_limit.cont)
    (fun _ hz hc _ h => p.tested_limit (hz.of_le (by simp)) hc h) ht x

structure EulerEquations (σ T : ℝ) (r : ℝ → Pt n → ℝ) (v : ℝ → Pt n → Pt n) : Prop where
  density : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => r s x)
    (-fderiv ℝ (r t) x (v t x) - r t x * PDE.divergence (v t) x) t
  velocity : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, HasDerivAt (fun s => v s x)
    (-fderiv ℝ (v t) x (v t x) + physicalAlignment σ (r t) (v t) x) t

theorem LocalExtraction.euler (hp : NonnegativeData Z) :
    EulerEquations σ b.T (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity) := by
  constructor
  · intro t ht x
    rw [fderiv_apply_eq_sum_smul_partialDeriv]
    exact p.density_equation x ht
  exact fun _ ht x => p.velocity_equation hp x ht

theorem inviscid_limit (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ∃ b : TimedFamily hk hs hd μ Z, ∃ p : LocalExtraction b, ∃ r : Path (Mass n) b.T,
      Tendsto (b.e ∘ p.φ) atTop (𝓝 0) ∧
      LocalC 1 (b.rho ∘ p.φ) p.rho ∧
      (∀ i, LocalC 2 (fun j z => b.vel (p.φ j) z i) (p.vel i)) ∧
      Tendsto (b.massPath ∘ p.φ) atTop (𝓝 r) ∧
      r b.zeroTime = massClass Z.1 ∧
      (⇑Z.2.val.1 =ᵐ[volume] fun x => p.velocity (x,b.zeroTime)) ∧
      (∀ s, (⇑(r s) =ᵐ[volume] fun x => p.rho (x,s)) ∧
        ‖r s‖ = ‖massClass Z.1‖ ∧
        ∀ x, 0 ≤ p.rho (x,s) ∧ ‖p.velocity (x,s)‖ ≤ ‖Z.2.val.1‖) ∧
      EulerEquations σ b.T (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity) := by
  let b := Classical.choice (timed_family hk hs hd μ Z hp)
  let p := Classical.choice b.extract
  obtain ⟨r,hr,h0,hm⟩ := p.global_mass hp
  exact ⟨b,p,r,p.viscosity,p.density_limit,p.velocity_limit,hr,h0,p.velocity_trace,
    fun s => ⟨(hm s).1,(hm s).2.2.1,fun x => ⟨(hm s).2.1 x,p.speed_bound hp s x⟩⟩,p.euler hp⟩

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.density_equation
#print axioms EAS.Mild.LocalExtraction.euler
#print axioms EAS.Mild.inviscid_limit

