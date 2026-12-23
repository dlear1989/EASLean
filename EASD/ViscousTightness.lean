import EASD.ViscousTailMass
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

theorem TimedFamily.initial_tight (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ j, tailMass ((l:ℝ)+1) (b.sliceR j b.zeroTime) < ε := by
  let v := massClass Z.1
  have hv : Integrable (⇑v) := (density_L1_representative v _ EventuallyEq.rfl).1
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (b.mass_initial.eventually (Metric.ball_mem_nhds _ (half_pos he)))
  have hh (i : Fin N) := (tail_zero
    (density_L1_representative _ _ (b.mass_rep i.val b.zeroTime)).1).eventually (gt_mem_nhds he)
  filter_upwards [eventually_all.mpr hh,(tail_zero hv).eventually (gt_mem_nhds (half_pos he))]
    with l hl h j
  by_cases hj : j < N
  · exact hl ⟨j,hj⟩
  have hd : dist (b.mass j b.zeroTime) v < ε/2 := hN j (le_of_not_gt hj)
  rw [dist_eq_norm] at hd
  exact (tail_compare _ (b.mass_rep j b.zeroTime) (EventuallyEq.rfl (f:=⇑v))).trans_lt
    ((add_lt_add h hd).trans_eq (add_halves ε))

theorem TimedFamily.tail_identity (hp : NonnegativeData Z) (j : ℕ) (s : Icc (0:ℝ) b.T)
    (R : ℝ) :
    tailMass R (b.sliceR j s) = ‖b.mass j b.zeroTime‖ - insideMass R (b.sliceR j s) := by
  have h := b.positive_mass hp j s
  rw [tail_eq _ h.2.2.1,show (fun x => |b.sliceR j s x|) = b.sliceR j s from
    funext fun x => abs_of_nonneg (h.1 x),h.2.2.2]

theorem TimedFamily.tight (hp : NonnegativeData Z) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ j s, tailMass ((l:ℝ)+1) (b.sliceR j s) < ε := by
  filter_upwards [b.initial_tight (half_pos he),b.small_drift hp (half_pos he)]
    with l hl hh j s
  have hi := hl j
  rw [b.tail_identity hp] at hi ⊢
  linarith [(abs_lt.mp (hh j s)).1]

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.initial_tight
#print axioms EAS.Mild.TimedFamily.tail_identity
#print axioms EAS.Mild.TimedFamily.tight

