import EASD.MildVanishingFamily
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

omit [NeZero n] in
theorem sup_rep_bound (f : HeatLp n ∞ (Pt n)) {g : Pt n → Pt n}
    (he : ⇑f =ᵐ[volume] g) {M : ℝ} (hm : 0 ≤ M) (hg : ∀ x, ‖g x‖ ≤ M) :
    ‖f‖ ≤ M := by
  have hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ M := he.mono fun x h => h.symm ▸ hg x
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal hm)

include hk in
theorem uniform_columns :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {u : Path (StateSpace n (k+1)) T},
    ContDiff ℝ (⊤ : ℕ∞) (shiftPath u) → ∀ (s : Icc (0:ℝ) T) (a : List (Fin n)),
    a.length ≤ 2 → ‖(derivativePath u a s).2.val.1‖ ≤ C * ‖(u s).2‖ := by
  obtain ⟨C,hC,h⟩ := article_velocity_W2Infinity
    (by push_cast; linarith : (n : ℝ) / 2 + 1 < (k+1 : ℕ))
  refine ⟨C,hC,?_⟩
  intro T u hu s a ha
  obtain ⟨V,hV,hv⟩ := h (u s).2
  let q := Classical.choice (spatial_of_orbit (orderBound hk) hu)
  exact (sup_rep_bound _ (velocity_derivative (orderBound hk) hu q s a) (norm_nonneg V)
    (column_bound V _ ((eval_spatial q.smoothV s).of_le (by simp))
      (hV.trans (q.repV s)) a ha)).trans hv

end
end EAS.Mild
#print axioms EAS.Mild.sup_rep_bound
#print axioms EAS.Mild.uniform_columns

