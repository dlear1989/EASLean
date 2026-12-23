import EASD.ViscousHighJet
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

include hk in
theorem scalar_jet_small (a : List (Fin n)) (ha : a.length ≤ 2)
    (M : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (U : VelocitySpace n (k+2) ℝ) (f : Pt n → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ⇑U.val.1 =ᵐ[volume] f → ‖U‖ ≤ M → ‖U.val.1‖ < d →
      ‖iteratedPartialDeriv a f 0‖ < ε := by
  obtain ⟨B,D,hB,hD,h⟩ := high_piece (k+2) n
  obtain ⟨A,hA,hb⟩ := low_jet_bound a
  obtain ⟨L,hL⟩ := sobolev_jet hk (m := k+2) a (by omega)
  have hm : (n : ℝ) < 2 * (↑(k+2 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨δ,hδ,hw⟩ := weak_modulus (sobolevBoundedBaseCLM hm) (hSup_injective hm)
    L (B*M) (half_pos he)
  refine ⟨min (δ/(D+1)) ((ε/2)/(A+1)),by positivity,?_⟩
  intro U f hf hr hu hp
  obtain ⟨H,hH,hM,hS⟩ := h U f hr
  have hh : ‖L H‖ < ε/2 := by
    refine hw H (hM.trans (mul_le_mul_of_nonneg_left hu hB)) ((hS hm).trans_lt ?_)
    have hx := (lt_div_iff₀ (by positivity : 0 < D+1)).mp (lt_min_iff.mp hp).1
    nlinarith [norm_nonneg U.val.1]
  have hl : ‖iteratedPartialDeriv a (lowReal U.val.1) 0‖ < ε/2 := by
    apply (hb _ _).trans_lt
    have hx := (lt_div_iff₀ (by positivity : 0 < A+1)).mp (lt_min_iff.mp hp).2
    nlinarith [norm_nonneg U.val.1]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (lowReal U.val.1) := realLowCutoff_smooth _ _
  have hx : L H = iteratedPartialDeriv a f 0 - iteratedPartialDeriv a (lowReal U.val.1) 0 :=
    (hL _ _ (hf.sub hc) hH).trans (congrFun
      (iteratedPartialDeriv_sub_of_contDiff a (hf.of_le (by simp)) (hc.of_le (by simp))) 0)
  rw [sub_eq_iff_eq_add.mp hx.symm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hh hl).trans_eq (add_halves ε))

end
end EAS.Mild
#print axioms EAS.Mild.scalar_jet_small

