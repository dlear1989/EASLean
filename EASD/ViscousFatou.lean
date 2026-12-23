import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Representatives.FirstOrder
import EASD.ViscousSobolevLimit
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

open scoped Gradient
theorem fatou_row (u : ℕ → DomainLp n 1 ℝ) (f : ℕ → Pt n → ℝ) (g : Pt n → ℝ)
    (hu : ∀ j, ⇑(u j) =ᵐ[volume] f j) (hg : Continuous g)
    (h : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) {M : ℝ} (hb : ∀ j, ‖u j‖ ≤ M) :
    MemLp g 1 (domainMeasure n univ) ∧
      ∀ v : DomainLp n 1 ℝ, ⇑v =ᵐ[domainMeasure n univ] g → ‖v‖ ≤ M := by
  have hm := (norm_nonneg _).trans (hb 0)
  have he : ∀ᵐ x ∂domainMeasure n univ, Tendsto (fun j => u j x) atTop (𝓝 (g x)) := by
    simp only [domainMeasure,Measure.restrict_univ]
    filter_upwards [ae_all_iff.mpr hu] with x hx
    exact (h x).congr' (Eventually.of_forall fun j => (hx j).symm)
  have hh : eLpNorm g 1 (domainMeasure n univ) ≤ ENNReal.ofReal M := by
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => Lp.aestronglyMeasurable (u j)) g
      hg.aestronglyMeasurable he).trans
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb'
    obtain ⟨j,hj⟩ := hb'.exists
    exact hj.trans ((ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top _) hm).mpr
      (by rw [← Lp.norm_def]; exact hb j))
  refine ⟨hh.trans_lt ENNReal.ofReal_lt_top,?_⟩
  intro v hv
  rw [Lp.norm_def,eLpNorm_congr_ae hv]
  exact (ENNReal.le_ofReal_iff_toReal_le (hh.trans_lt ENNReal.ofReal_lt_top).ne hm).mp hh

theorem row_partial (D : DensitySpace n k) {f : Pt n → ℝ}
    (hf : ContDiff ℝ 1 f) (hr : ⇑(massClass D) =ᵐ[volume] f) (i : Fin n) :
    ⇑(D.val.2.val (singleDerivIndex n i)) =ᵐ[volume] PDE.partialDeriv i f := by
  filter_upwards [gradientClass_ae D i,gradient_of_rep D hf hr] with x hx hy
  exact hx.symm.trans ((congrArg (fun w : Pt n => w i) hy).trans (gradient_apply_eq_partialDeriv f x i))

end
end EAS.Mild
#print axioms EAS.Mild.fatou_row
#print axioms EAS.Mild.row_partial

