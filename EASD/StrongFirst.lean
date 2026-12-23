import EASD.StrongDensitySource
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

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

omit [NeZero n] in
theorem first_ae {q : ℝ≥0∞} [Fact (1 ≤ q)] (V : W^{m+1,q}(ℝ^n)) (i : Fin n)
    {f : Pt n → ℝ} (hf : ContDiff ℝ 1 f) (hr : baseRepresentative V =ᵐ[volume] f) :
    ⇑(V.val (derivIndexOfList [i] (by simp))) =ᵐ[volume] iteratedPartialDeriv [i] f := by
  have he : baseRepresentative V =ᵐ[domainMeasure n univ] f := by
    simpa only [domainMeasure,Measure.restrict_univ] using hr
  have hw := (V.property.hasWeakDerivativeOn_list [i] (by simp)).congr_ae he (EventuallyEq.refl _ _)
  have hc := hasWeakDerivativeOn_iteratedPartialDeriv_finite (Ω:=univ) [i]
    (by simpa using hf : ContDiff ℝ (([i] : List (Fin n)).length : ℕ∞) f)
  simpa only [domainMeasure,Measure.restrict_univ] using hw.unique_ae isOpen_univ hc

theorem BoundedLimit.rBase (t : ℝ) :
    baseRepresentative (w.rH t) =ᵐ[volume] liftSlab b.ht.le p.rho t :=
  (mass_base (w.state t).1).symm.trans (w.density _)

theorem BoundedLimit.rFirst (t : ℝ) (i : Fin n) :
    ⇑(sobolevWordVolumeCLM [i] (w.rH t)) =ᵐ[volume] liftSlab b.ht.le (slabPartial [i] p.rho) t := by
  have h := first_ae (w.rH t) i (p.density_limit.regular (projIcc 0 b.T b.ht.le t)) (w.rBase t)
  simp only [sobolevWordVolumeCLM,ContinuousLinearMap.comp_apply,wordCoordinateCLM_of_le [i]
    (by simp : [i].length ≤ k+1),wkpCoordinateCLM_apply]
  exact (wholeSpaceRowCLM_ae 2 _).trans h

theorem BoundedLimit.field_base (t : ℝ) (j : Fin n) :
    ⇑(wholeSpaceRowCLM ∞ ((w.field t j).val (baseIndex n 1))) =ᵐ[volume]
      (fun x => liftSlab b.ht.le p.velocity t x j) :=
  (wholeSpaceRowCLM_ae ∞ _).trans ((velocityComponentW1_base_ae
    (velocityExponent (orderBound hk)) (w.state t).2 j).trans
    ((w.velocity _).mono fun _ h => congrArg (fun z : Pt n => z j) h))

theorem BoundedLimit.div_rep (t : ℝ) (j : Fin n) :
    ⇑(divergenceCoefficient (orderBound hk) (w.state t).2 j).val.1 =ᵐ[volume]
      liftSlab b.ht.le (slabPartial [j] (fun z => p.velocity z j)) t := by
  let V := w.field t j
  have ha : baseRepresentative V =ᵐ[volume] (fun x => liftSlab b.ht.le p.velocity t x j) :=
    (wholeSpaceRowCLM_ae ∞ _).symm.trans (w.field_base t j)
  have hc : ContDiff ℝ 1 (fun x => liftSlab b.ht.le p.velocity t x j) :=
    ((p.velocity_limit j).regular (projIcc 0 b.T b.ht.le t)).of_le (by norm_num)
  have hh : ⇑(V.val (singleDerivIndex n j)) =ᵐ[volume] _ := first_ae V j hc ha
  have he := (wholeSpaceRowCLM_ae ∞ ((w.field t j).val (singleDerivIndex n j))).trans hh
  rw [w.field_eq,densityVelocityCoefficients_deriv] at he
  rw [divergenceCoefficient,homogeneousGradientCLM_base]
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.first_ae
#print axioms EAS.Mild.BoundedLimit.rBase
#print axioms EAS.Mild.BoundedLimit.rFirst
#print axioms EAS.Mild.BoundedLimit.field_base
#print axioms EAS.Mild.BoundedLimit.div_rep

