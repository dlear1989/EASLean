import EASD.ViscousVectorLimit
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

theorem TimedFamily.speed_bound (hp : NonnegativeData Z) (j : ℕ) (s : Icc (0:ℝ) b.T)
    (x : Pt n) : ‖b.vel j (x,s)‖ ≤ ‖Z.2.val.1‖ := by
  obtain ⟨q,hr,_⟩ := b.classical hp j
  have he : b.U j b.zeroTime = mollifyState μ (b.pos j) Z := viscous_trace hk hs hd (b.solves j)
  have hM : q.speed 0 ≤ ‖Z.2.val.1‖ := by
    change ‖(q.U b.zeroTime.val).val.1‖ ≤ _
    rw [(hr b.zeroTime).1,he]
    exact norm_mollifyBase_le μ (b.pos j) Z.2.val.1
  have hh := (q.low_bounds hk hs hd (b.pos j).le _ s.property).2.2.trans hM
  unfold EAS.UniformTime.Slab.speed at hh
  rw [(hr s).1] at hh
  exact (continuous_class_bound _ (eval_spatial (b.rep j).smoothV s).continuous
    ((b.rep j).repV s) x).trans hh

theorem LocalExtraction.speed_bound (hp : NonnegativeData Z) (s : Icc (0:ℝ) b.T)
    (x : Pt n) : ‖p.velocity (x,s)‖ ≤ ‖Z.2.val.1‖ :=
  le_of_tendsto' (p.vel_point s x).norm (fun j => b.speed_bound hp (p.φ j) s x)

theorem LocalExtraction.velocity_trace :
    ⇑Z.2.val.1 =ᵐ[volume] fun x => p.velocity (x,b.zeroTime) := by
  have hm : (n : ℝ) < 2 * (↑(k+2 : ℕ) : ℝ) := by push_cast; linarith
  have ht := (baseMap.continuous.tendsto Z.2).comp
    (mollifyVelocity_tendsto_of_order hm μ Z.2 b.e b.pos b.tend)
  have he (j) : (b.U j b.zeroTime).2.val.1 = baseMap (mollifyVelocity μ (b.pos j) Z.2) :=
    congrArg (fun X : StateSpace n (k+1) => X.2.val.1) (viscous_trace hk hs hd (b.solves j))
  have hh : Tendsto (fun j => (b.U (p.φ j) b.zeroTime).2.val.1) atTop (𝓝 Z.2.val.1) := by
    simp_rw [he]
    exact ht.comp p.mono.tendsto_atTop
  obtain ⟨ψ,hψ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hh).exists_seq_tendsto_ae
  filter_upwards [hp,ae_all_iff.mpr (fun j => (b.rep j).repV b.zeroTime)] with x hx hx'
  exact tendsto_nhds_unique hx (((p.vel_point b.zeroTime x).comp hψ.tendsto_atTop).congr'
    (Eventually.of_forall fun j => (hx' (p.φ (ψ j))).symm))

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.speed_bound
#print axioms EAS.Mild.LocalExtraction.speed_bound
#print axioms EAS.Mild.LocalExtraction.velocity_trace

