import EASD.ViscousSlabDrift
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

def TimedFamily.zeroTime : Icc (0:ℝ) b.T := ⟨0,le_rfl,b.ht.le⟩
def TimedFamily.mass (j : ℕ) (s : Icc (0:ℝ) b.T) := massClass (b.U j s).1
def TimedFamily.sliceR (j : ℕ) (s : Icc (0:ℝ) b.T) (x : Pt n) := b.rho j (x,s)

theorem TimedFamily.mass_rep (j : ℕ) (s : Icc (0:ℝ) b.T) :
    ⇑(b.mass j s) =ᵐ[volume] b.sliceR j s := (b.rep j).repR s

theorem TimedFamily.mass_initial :
    Tendsto (fun j => b.mass j b.zeroTime) atTop (𝓝 (massClass Z.1)) := by
  have he (j) : b.mass j b.zeroTime = massMap (mollifyDensity μ (b.pos j) Z.1) :=
    congrArg (fun X : StateSpace n (k+1) => massClass X.1) (viscous_trace hk hs hd (b.solves j))
  simp_rw [he]
  exact (massMap.continuous.tendsto Z.1).comp (mollifyDensity_tendsto μ Z.1 b.e b.pos b.tend)

theorem TimedFamily.classical (hp : NonnegativeData Z) (j : ℕ) :
    ∃ p : EAS.UniformTime.Slab n k σ (b.e j) b.T, Realizes p (b.U j) ∧
      ∀ s : Icc (0:ℝ) b.T, b.sliceR j s = fun x => p.R (x,s.val) := by
  obtain ⟨p,_,hr⟩ := mollified_classical_lift hk hs hd (b.pos j) μ (b.pos j) Z hp
    b.T b.ht.le (b.U j) (b.solves j)
  refine ⟨p,hr,?_⟩
  intro s
  have he : ⇑(b.mass j s) =ᵐ[volume] fun x => p.R (x,s.val) := by
    have hu := p.repR s.val s.property
    rw [(hr s).2.2.1] at hu
    exact hu
  exact Measure.eq_of_ae_eq ((b.mass_rep j s).symm.trans he)
    (eval_spatial (b.rep j).smoothR s).continuous (p.slice_smooth s.val).continuous

theorem TimedFamily.positive_mass (hp : NonnegativeData Z) (j : ℕ) (s : Icc (0:ℝ) b.T) :
    (∀ x, 0 ≤ b.sliceR j s x) ∧ ‖b.mass j s‖ = ‖b.mass j b.zeroTime‖ ∧
    Integrable (b.sliceR j s) ∧ (∫ x, b.sliceR j s x) = ‖b.mass j b.zeroTime‖ := by
  obtain ⟨p,hr,hf⟩ := b.classical hp j
  have h := p.low_bounds hk hs hd (b.pos j).le _ s.property
  have ha (x) : 0 ≤ b.sliceR j s x := by rw [hf s]; exact h.1 x
  have he : ‖b.mass j s‖ = ‖b.mass j b.zeroTime‖ :=
    (congrArg norm (hr s).2.2.1).symm.trans
      (h.2.1.trans (congrArg norm (hr b.zeroTime).2.2.1))
  have hi := density_L1_representative _ _ (b.mass_rep j s)
  exact ⟨ha,he,hi.1,(integral_congr_ae (Eventually.of_forall fun x =>
    (abs_of_nonneg (ha x)).symm)).trans (hi.2.trans he)⟩

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.mass_rep
#print axioms EAS.Mild.TimedFamily.mass_initial
#print axioms EAS.Mild.TimedFamily.classical
#print axioms EAS.Mild.TimedFamily.positive_mass

