import EASD.ViscousLowJet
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

theorem high_piece (m : ℕ) (n : ℕ) [NeZero n] :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (U : VelocitySpace n m ℝ)
      (f : Pt n → ℝ), ⇑U.val.1 =ᵐ[volume] f →
      ∃ H : W^{m,2}(ℝ^n), baseRepresentative H =ᵐ[volume] (f - lowReal U.val.1) ∧
        ‖H‖ ≤ B * ‖U‖ ∧
        ∀ h : (n : ℝ) < 2 * m, ‖sobolevBoundedBaseCLM h H‖ ≤ D * ‖U.val.1‖ := by
  obtain ⟨C,hC,h⟩ := real_frequency_graph_split_norm (n := n) (k := m) (m := 0)
  obtain ⟨A,hA,hb⟩ := low_jet_bound (n := n) []
  refine ⟨C*n,1+A,by positivity,by positivity,?_⟩
  intro U f hf
  obtain ⟨L,H,he,hl,hh⟩ := h U
  have hr : baseRepresentative H =ᵐ[volume] (f - lowReal U.val.1) := by
    filter_upwards [he,hl,hf] with x hx hy hz
    change baseRepresentative L x = lowReal U.val.1 x at hy
    simp only [Pi.sub_apply,← hz,hx,hy,add_sub_cancel_left]
  refine ⟨H,hr,hh.trans ?_,?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have hu : ‖U.val.2‖ ≤ ‖U‖ := le_max_right _ _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j => fun _ =>
        (norm_le_pi_norm U.val.2 (fun _ => j)).trans hu)
  intro hm
  have ha : ∀ᵐ x ∂volume, ‖sobolevBoundedBaseCLM hm H x‖ ≤ (1+A)*‖U.val.1‖ := by
    filter_upwards [(sobolevBoundedBaseCLM_ae hm H).trans hr,hf,base_ae_bound U.val.1]
      with x hx hy hz
    rw [hx,Pi.sub_apply,← hy,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add hz (hb _ x))
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound ha)).trans_eq (ENNReal.toReal_ofReal (by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.high_piece

