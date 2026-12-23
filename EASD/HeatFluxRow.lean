import EASD.HeatDivergence
import EASD.MildForceOperator
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
variable {n k m : ℕ} {t : ℝ}

def vectorRow (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Pt n) p (domainMeasure n Set.univ) →L[ℝ] HeatLp n p (Pt n) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (show MeasurePreserving (id : Pt n → Pt n)
    volume (domainMeasure n Set.univ) from by
      simpa only [domainMeasure, Measure.restrict_univ] using MeasurePreserving.id volume)).toContinuousLinearMap

def fluxRow (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m) :
    W^{m,p}(ℝ^n; Pt n) →L[ℝ] HeatLp n p (Pt n) :=
  (vectorRow n p).comp (VectorValued.coordinateCLM a)

theorem fluxRow_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : DerivIndex n m)
    (V : W^{m,p}(ℝ^n; Pt n)) : ⇑(fluxRow p a V) =ᵐ[volume] V.val a :=
  Lp.coeFn_compMeasurePreserving (V.val a) _

def post {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (B : X →L[ℝ] Y →L[ℝ] Z) : X →L[ℝ] Y →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ Y Z W L).comp B

theorem post_norm {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (B : X →L[ℝ] Y →L[ℝ] Z) :
    ‖post L B‖ ≤ ‖L‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖L.comp (B x)‖ ≤ _
  rw [mul_assoc]
  exact (L.opNorm_comp_le (B x)).trans (mul_le_mul_of_nonneg_left (B.le_opNorm x) (norm_nonneg L))

end
end EAS.Mild
#print axioms EAS.Mild.vectorRow
#print axioms EAS.Mild.fluxRow
#print axioms EAS.Mild.fluxRow_ae
#print axioms EAS.Mild.post
#print axioms EAS.Mild.post_norm