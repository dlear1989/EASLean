import EASD.ViscousFamilyMass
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

theorem TimedFamily.drift (hp : NonnegativeData Z) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ j s,
      |insideMass R (b.sliceR j s) - insideMass R (b.sliceR j b.zeroTime)| ≤
        (A*R⁻¹*‖Z.2.val.1‖+B*(R⁻¹)^2)*‖massClass Z.1‖*b.T := by
  obtain ⟨A,hA,hg⟩ := PDE.Analysis.exists_norm_fderiv_radialCutoff_le n
  obtain ⟨B,hB,hl⟩ := exists_abs_laplacian_radialCutoff_le (n := n)
  refine ⟨A,B,hA,hB,?_⟩
  intro R hR j s
  obtain ⟨p,hr,hf⟩ := b.classical hp j
  have he : b.U j b.zeroTime = mollifyState μ (b.pos j) Z := viscous_trace hk hs hd (b.solves j)
  have hM : p.speed 0 ≤ ‖Z.2.val.1‖ := by
    change ‖(p.U b.zeroTime.val).val.1‖ ≤ _
    rw [(hr b.zeroTime).1,he]
    exact norm_mollifyBase_le μ (b.pos j) Z.2.val.1
  have hN : ‖p.r 0‖ ≤ ‖massClass Z.1‖ := by
    change ‖p.r b.zeroTime.val‖ ≤ _
    rw [(hr b.zeroTime).2.2.1,he]
    exact L1_mollify_le μ (b.pos j) (massClass_mollify μ (b.pos j) Z.1)
  rw [hf s,hf b.zeroTime]
  exact slab_drift hk hs hd (b.pos j) p (b.small j) hM hN s.val s.property R hR
    _ _ (by positivity) (by positivity) (hg R hR) (hl R hR)

theorem TimedFamily.small_drift (hp : NonnegativeData Z) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ j s, |insideMass ((l:ℝ)+1) (b.sliceR j s) -
      insideMass ((l:ℝ)+1) (b.sliceR j b.zeroTime)| < ε := by
  obtain ⟨A,B,_,_,h⟩ := b.drift hp
  have ht : Tendsto (fun l : ℕ => ((l:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := ((((ht.const_mul A).mul_const ‖Z.2.val.1‖).add
    ((ht.pow 2).const_mul B)).mul_const ‖massClass Z.1‖).mul_const b.T
  simp only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with l hl j s
  exact (h _ (by positivity : 0 < (l:ℝ)+1) j s).trans_lt hl

end
end EAS.Mild
#print axioms EAS.Mild.TimedFamily.drift
#print axioms EAS.Mild.TimedFamily.small_drift

