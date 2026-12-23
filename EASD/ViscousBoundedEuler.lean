import EASD.ViscousStateLimit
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

theorem BoundedLimit.initial (hp : NonnegativeData Z) : w.W b.zeroTime = Z := by
  obtain ⟨r,_,h0,hr⟩ := p.global_mass hp
  have hh := (hr b.zeroTime).1
  rw [h0] at hh
  apply observe_injective
  rw [observe_apply,observe_apply]
  exact Prod.ext (Lp.ext ((w.density _).trans hh.symm))
    (Lp.ext ((w.velocity _).trans p.velocity_trace.symm))

theorem BoundedLimit.mass_continuous (hp : NonnegativeData Z) :
    Continuous (fun s => massClass (w.W s).1) := by
  obtain ⟨r,_,_,hr⟩ := p.global_mass hp
  have he : (fun s => massClass (w.W s).1) = ⇑r :=
    funext fun s => Lp.ext ((w.density s).trans (hr s).1.symm)
  rw [he]
  exact r.continuous

theorem BoundedLimit.speed_lipschitz (s t : Icc (0:ℝ) b.T) :
    ‖(w.W s).2.val.1 - (w.W t).2.val.1‖ ≤ b.C * ‖s.val - t.val‖ := by
  refine sup_rep_bound _ ((Lp.coeFn_sub _ _).trans ((w.velocity s).sub (w.velocity t)))
    (mul_nonneg b.nonneg (norm_nonneg _)) ?_
  intro x
  apply le_of_tendsto' (((p.vel_point s x).sub (p.vel_point t x)).norm)
  intro j
  let q := b.rep (p.φ j)
  exact (continuous_class_bound _
    ((eval_spatial q.smoothV s).continuous.sub (eval_spatial q.smoothV t).continuous)
    ((Lp.coeFn_sub _ _).trans ((q.repV s).sub (q.repV t))) x).trans
    ((b.time (p.φ j)).velocity s t)

theorem bounded_euler (Z : StateSpace n (k+1)) (hp : NonnegativeData Z) :
    ∃ b : TimedFamily hk hs hd μ Z, ∃ p : LocalExtraction b, ∃ w : BoundedLimit p,
      w.W b.zeroTime = Z ∧ (∀ s, ‖w.W s‖ ≤ limitCap Z) ∧
      Continuous (fun s => massClass (w.W s).1) ∧
      (∀ s t, ‖(w.W s).2.val.1 - (w.W t).2.val.1‖ ≤ b.C * ‖s.val - t.val‖) ∧
      EulerEquations σ b.T (liftSlab b.ht.le p.rho) (liftSlab b.ht.le p.velocity) := by
  let b := Classical.choice (timed_family hk hs hd μ Z hp)
  let p := Classical.choice b.extract
  let w := Classical.choice (p.bounded hp)
  exact ⟨b,p,w,w.initial hp,w.bound,w.mass_continuous hp,w.speed_lipschitz,p.euler hp⟩

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.initial
#print axioms EAS.Mild.BoundedLimit.mass_continuous
#print axioms EAS.Mild.BoundedLimit.speed_lipschitz
#print axioms EAS.Mild.bounded_euler

