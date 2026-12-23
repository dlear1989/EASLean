import EASD.MildVelocityCurve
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






open scoped Gradient Laplacian
theorem gradient_of_rep (Z : DensitySpace n k) {R : Pt n → ℝ}
    (hc : ContDiff ℝ 1 R) (he : ⇑(massClass Z) =ᵐ[volume] R) :
    ⇑(gradientClass Z) =ᵐ[volume] gradient R := by
  have hh (i : Fin n) : (fun x => gradientClass Z x i) =ᵐ[volume] fun x => gradient R x i := by
    apply (gradientClass_ae Z i).trans
    have hb : ⇑(Z.val.2.val (baseIndex n 1)) =ᵐ[domainMeasure n (⊤ : TopologicalSpace.Opens (Pt n))] R := by
      simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
        (massClass_ae Z).symm.trans he
    have hw := (Z.val.2.property (singleDerivIndex n i)).congr_ae hb EventuallyEq.rfl
    rw [singleDerivIndex_toList] at hw
    have hd := hw.ae_eq (VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiff
      (k := 1) hc [i] (by simp))
    simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ,
      gradient_apply_eq_partialDeriv,iteratedPartialDeriv] using hd
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact PiLp.ext hx

theorem gradient_slice (Z : DensitySpace n k) {R : Pt n × ℝ → ℝ} (t : ℝ)
    (hc : ContDiff ℝ 3 R) (he : ⇑(massClass Z) =ᵐ[volume] fun x => R (x,t)) :
    ⇑(gradientClass Z) =ᵐ[volume] gradient (fun x => R (x,t)) :=
  gradient_of_rep Z ((hc.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).comp
    (contDiff_id.prodMk contDiff_const)) he

end
end EAS.Mild
#print axioms EAS.Mild.gradient_of_rep
#print axioms EAS.Mild.gradient_slice