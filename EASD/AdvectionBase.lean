import EASD.HeatAdvection
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def advColumn (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    VField n k →L[ℝ] HeatLp n ∞ (Pt n) :=
  (fluxRow ∞ (derivIndexOfList [i] (by simp : [i].length ≤ 1))).comp
    (velocityW1CLM (velocityExponent hk))

theorem advColumn_ae (i : Fin n) (U : VField n k)
    (u : Pt n → Pt n) (hu : ContDiff ℝ 1 u) (he : ⇑U.val.1 =ᵐ[volume] u) :
    ⇑(advColumn hk i U) =ᵐ[volume] partialDeriv i u := by
  let W := velocityW1CLM (velocityExponent hk) U
  have hb : (W.val (baseIndex n 1) : Pt n → Pt n) =ᵐ[domainMeasure n Set.univ] u := by
    simp only [domainMeasure, Measure.restrict_univ]
    exact
      (vectorHomogeneousSobolevCLM_base_ae (r := 1) (velocityExponent hk) U).trans he
  have hw := (W.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae hb EventuallyEq.rfl
  have hc : VectorValued.HasWeakDerivativeOn ⊤ [i] u (partialDeriv i u) :=
    VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv_of_contDiff
      (k := 1) (by simpa using hu) [i] le_rfl
  apply (fluxRow_ae ∞ (derivIndexOfList [i] (by simp : [i].length ≤ 1)) W).trans
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hw.ae_eq hc

def advCoordinate (i : Fin n) : VField n k →L[ℝ] HeatLp n ∞ ℝ :=
  ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).compLpL ∞ volume).comp baseMap

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def sumBilinear (A : Fin n → X →L[ℝ] X →L[ℝ] Y) := ∑ i, A i

omit [NeZero n] in
theorem sumBilinear_apply (A : Fin n → X →L[ℝ] X →L[ℝ] Y) (x y : X) :
    sumBilinear A x y = ∑ i, A i x y := by simp only [sumBilinear, sum_apply]
end

def advBase (hk : (n : ℝ) < 2 * k) :
    VField n k →L[ℝ] VField n k →L[ℝ] HeatLp n ∞ (Pt n) :=
  sumBilinear fun i : Fin n => ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pt n →L[ℝ] Pt n).holderL
    volume ∞ ∞ ∞).bilinearComp (advCoordinate i) (advColumn hk i)

theorem advBase_ae (U V : VField n k) (v : Pt n → Pt n)
    (hv : ContDiff ℝ 1 v) (he : ⇑V.val.1 =ᵐ[volume] v) :
    ⇑(advBase hk U V) =ᵐ[volume] vectorAdvection U.val.1 v := by
  rw [advBase, sumBilinear_apply]
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  have hh (i : Fin n) :
      ∀ᵐ x ∂volume, ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pt n →L[ℝ] Pt n).holder
        ∞ (advCoordinate i U) (advColumn hk i V)) x = U.val.1 x i • partialDeriv i v x := by
    have hc : ⇑(advCoordinate i U) =ᵐ[volume] fun x => U.val.1 x i :=
      (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).coeFn_compLpL U.val.1
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) (advCoordinate i U) (advColumn hk i V),
      hc, advColumn_ae hk i V v hv he] with x hx h1 h2
    exact hx.trans (by change advCoordinate i U x • advColumn hk i V x = _; rw [h1,h2])
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

end
end EAS.Mild
#print axioms EAS.Mild.sumBilinear
#print axioms EAS.Mild.sumBilinear_apply
#print axioms EAS.Mild.advColumn
#print axioms EAS.Mild.advColumn_ae
#print axioms EAS.Mild.advCoordinate
#print axioms EAS.Mild.advBase
#print axioms EAS.Mild.advBase_ae