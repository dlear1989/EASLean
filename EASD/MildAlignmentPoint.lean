import EASD.MildAlignmentContinuous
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
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


include hk hs hd in
theorem alignment_continuous (X : StateSpace n k) {ρ : Pt n → ℝ} {b : Pt n → Pt n}
    (hr : Continuous ρ) (hr' : ⇑(massClass X.1) =ᵐ[volume] ρ)
    (hc : Continuous b) (hb : ⇑X.2.val.1 =ᵐ[volume] b) :
    Continuous (physicalAlignment σ ρ b) := by
  have hi : Integrable ρ := (memLp_one_iff_integrable.mp (Lp.memLp (massClass X.1))).congr hr'
  have hu := continuous_class_bound _ hc hb
  have hρ : ∀ x, |ρ x| ≤ ‖densityProjection hk X‖ :=
    continuous_class_bound _ hr ((densityProjection_ae hk X).trans hr')
  have he := fun x => (physical_alignment_split hs hd hi hρ hc hu x).2
  unfold physicalAlignment
  simp_rw [he]
  exact (near_continuous hs hd hr hρ hc hu).add (far_continuous hs hi hc hu)

theorem velocity_source_rep (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) :
    ⇑(velocitySource hk0 hk hs hd μ u s).2.val.1 =ᵐ[volume]
      physicalAlignment σ (fun y => q.R y s) (fun y => q.V y s) -
        vectorAdvection (fun y => q.V y s) (fun y => q.V y s) := by
  have hf := (forceCLM_ae hk0 hk hs hd (u s).1 (u s).2).trans
    (physicalAlignment_congr (q.repR s) (q.repV s))
  have ha := advectSource_ae hk μ hu q s
  refine (Lp.coeFn_add (forceCLM hk0 hk hs hd (u s).1 (u s).2).val.1
    (advectSource hk μ u s).2.val.1).trans ?_
  filter_upwards [hf,ha,q.repV s] with x hx hy hz
  rw [Pi.add_apply,hx,hy,Pi.neg_apply,Pi.sub_apply,sub_eq_add_neg]
  simp only [vectorAdvection,hz]

end
end EAS.Mild
#print axioms EAS.Mild.alignment_continuous
#print axioms EAS.Mild.velocity_source_rep

