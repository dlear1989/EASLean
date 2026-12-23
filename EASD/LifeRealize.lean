import EASD.LifeCriterion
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


theorem BoundedLimit.realize (hp : NonnegativeData Z) (w : BoundedLimit p) :
    ∃ c : EulerPath σ Z b.T, ∀ t, c.W t = w.W t := by
  refine ⟨⟨b.ht,⟨w.W,w.strong_cont hp⟩,liftSlab b.ht.le p.rho,liftSlab b.ht.le p.velocity,
    w.initial hp,?_,?_,?_,?_,?_,?_,p.rhoRate_cont,p.euler_closed hp⟩,fun _ => rfl⟩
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
  · exact lift_cont b.ht.le (p.density_limit.joint [] (by simp))
  · exact lift_cont b.ht.le (p.joint_v [] (by simp)).cont

def LimitGrowth (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Y : StateSpace n (k+1)}, NonnegativeData Y →
    ∀ {d : TimedFamily hk hs hd μ Y} {q : LocalExtraction d} (v : BoundedLimit q),
    ∀ z : Icc (0:ℝ) d.T, (∀ a : Icc (0:ℝ) d.T, a ≤ z → coefficientSize hk (v.W a) ≤ B) →
      highSize (v.W z) ≤ highSize Y * Real.exp (K*z.val)

theorem local_high_of_limit (hl : LimitGrowth hk hs hd μ) : LocalHigh hk σ := by
  obtain ⟨C,hC,h⟩ := uniform_timed_family hk hs hd μ
  intro B hB
  obtain ⟨K,hK,hh⟩ := hl B hB
  refine ⟨K,hK,fun A hA => ⟨1/(2*C*A),by positivity,?_⟩⟩
  intro Y hp ha
  obtain ⟨d,hd'⟩ := h Y hp
  obtain ⟨q⟩ := d.extract
  obtain ⟨v⟩ := q.bounded hp
  obtain ⟨c,hc⟩ := v.realize hp
  refine ⟨d.T,?_,c,?_⟩
  · rw [hd']
    have hy := lt_of_lt_of_le zero_lt_one (initial_one Y)
    gcongr
  · intro z hz
    rw [hc]
    exact hh hp v z (fun a j => by rw [← hc]; exact hz a j)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.realize
#print axioms EAS.Mild.local_high_of_limit

