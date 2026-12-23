import SecondAlignment
namespace EAS.Second
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
variable {d : ℕ} {σ : ℝ} {M U : ℝ} {K H R : ℝ≥0}
local notation "X" => OriginSpace d

open SobolevSpace EAS.HomogeneousInterpolation AlignmentIntegrability
open scoped ENNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem alignment_hessian (hs : 0 < σ) (hd : σ < (d:ℝ)+1)
    {ρ : X → ℝ} {u : X → X} {g : Fin (d+1) → X → ℝ}
    {v : Fin (d+1) → Fin (d+1) → X → ℝ}
    {w : Fin (d+1) → Fin (d+1) → Fin (d+1) → X → ℝ}
    (hi : Integrable ρ) (hm : ∀ᵐ a ∂volume, ‖ρ a‖ ≤ M)
    (hu : ∀ᵐ a ∂volume, ‖u a‖ ≤ U)
    (hr : First ρ g R) (hv : ∀ l, First (fun x => u x l) (v l) K)
    (hw : ∀ l i, First (v l i) (w l i) H) :
    ∃ B : X → Fin (d+1) → Fin (d+1) → Fin (d+1) → ℝ,
      (∀ l i j, HasWeakDerivativeOn univ [i,j]
        (fun x => physicalAlignment σ ρ u x l) (fun x => B x l i j)) ∧
      eLpNorm B ∞ volume ≤ ENNReal.ofReal (boundC d σ *
        ((M+(∫ y, |ρ y|))*H + K*(R:ℝ) + (∫ y, |ρ y|)*(K+U))) := by
  choose b hb hbound using alignment_second hs hd hi hm hu hr hv hw
  let B := fun x l i j => b l i j x
  have meas (l i j) := (locallyIntegrableOn_univ.mp (hb l i j).locallyIntegrable_g).aestronglyMeasurable
  have hB : AEMeasurable B volume := by
    apply AEMeasurable.of_eval
    intro l
    apply AEMeasurable.of_eval
    intro i
    apply AEMeasurable.of_eval
    exact fun j => (meas l i j).aemeasurable
  refine ⟨B,hb,?_⟩
  rw [eLpNorm_exponent_top hB.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  have hall := ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_le_eLpNormEssSup (μ := volume) (f := b l i j)
  filter_upwards [hall] with x hx
  obtain ⟨l,hl⟩ := Finite.exists_max (fun l => ‖B x l‖)
  obtain ⟨i,hi'⟩ := Finite.exists_max (fun i => ‖B x l i‖)
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => ‖B x l i j‖)
  have hle : ‖B x‖ ≤ ‖B x l i j‖ :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hl).trans
      (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi').trans
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj))
  have h := hbound l i j
  rw [eLpNorm_exponent_top (meas l i j)] at h
  have hnorm : ‖B x‖ₑ ≤ ‖B x l i j‖ₑ := by
    simpa only [ofReal_norm] using (ENNReal.ofReal_le_ofReal hle)
  exact hnorm.trans ((hx l i j).trans h)

end
end EAS.Second
#print axioms EAS.Second.alignment_hessian
