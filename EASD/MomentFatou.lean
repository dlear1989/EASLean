import EASD.MomentLocal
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

open scoped NNReal
variable {T : ℝ}

theorem mass_fatou {f : ℕ → Pt n → ℝ} {g : Pt n → ℝ} {M : ℝ}
    (hi : ∀ i, Integrable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hg : Continuous g) (ht : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hb : ∀ i, (∫ x, f i x) ≤ M) :
    Integrable g ∧ (∫ x, g x) ≤ M := by
  have hm := (integral_nonneg (hp 0)).trans (hb 0)
  have hn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun x =>
    ge_of_tendsto (ht x) (Eventually.of_forall fun i => hp i x)
  have h : (∫⁻ x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal M := by
    have he (x) : ENNReal.ofReal (g x) =
        liminf (fun i => ENNReal.ofReal (f i x)) atTop :=
      (ENNReal.tendsto_ofReal (ht x)).liminf_eq.symm
    simp_rw [he]
    apply (lintegral_liminf_le' (f:=fun i x => ENNReal.ofReal (f i x))
      (fun i => (hi i).aemeasurable.ennreal_ofReal)).trans
    apply liminf_le_of_le (by isBoundedDefault)
    intro b a
    obtain ⟨i,j⟩ := a.exists
    apply j.trans
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i))]
    exact ENNReal.ofReal_le_ofReal (hb i)
  have h' := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr h'⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hg.aestronglyMeasurable]
  exact (ENNReal.le_ofReal_iff_toReal_le h'.ne hm).mp h

theorem moment_limit (x : Pt n) : Tendsto (fun j : ℕ => momentWeight ((j:ℝ)+1)⁻¹ x)
    atTop (𝓝 ‖x‖) := by
  have hy : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hd := hy.inv_tendsto_atTop
  have hh := (densityGradientPhi_tendsto_zero x).comp hd
  simpa [momentWeight,Function.comp_def,Pi.div_def] using hh.div
    (tendsto_const_nhds.add (hd.mul hh)) (by simp : (1:ℝ)+0*‖x‖ ≠ 0)

end
end EAS.Mild
#print axioms EAS.Mild.mass_fatou
#print axioms EAS.Mild.moment_limit

