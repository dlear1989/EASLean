import EASD.HighDensityCommutator
import PDE.Spaces.Sobolev.Calculus.Product.Interpolation
import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeCoordinates

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev
open scoped ENNReal Sobolev

namespace EAS.HomogeneousInterpolation
noncomputable section
set_option maxHeartbeats 800000

/-- Identity pullback of a whole-space row, at any Lp exponent. -/
def wholeSpaceRowCLM {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (domainMeasure n Set.univ) →L[ℝ] Lp ℝ p (volume : Measure (Point n)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (show MeasurePreserving (id : Point n → Point n)
    volume (domainMeasure n Set.univ) from by
      simpa only [domainMeasure, Measure.restrict_univ] using MeasurePreserving.id volume)).toContinuousLinearMap

theorem wholeSpaceRowCLM_ae {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp ℝ p (domainMeasure n Set.univ)) :
    (wholeSpaceRowCLM p u : Point n → ℝ) =ᵐ[volume] u := Lp.coeFn_compMeasurePreserving u _

theorem sobolevBoundedBase_memLp {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) : MemLp (wkpBaseCoordinateCLM R) ∞ (domainMeasure n Set.univ) := by
  obtain ⟨r, hr⟩ := exists_bounded_density_class hm R
  simpa only [domainMeasure, Measure.restrict_univ, wkpBaseCoordinateCLM_apply, baseRepresentative] using
    (Lp.memLp r).ae_eq hr.symm

/-- The actual bounded Sobolev base is a CLM, using the closed exponent lift
from PDEAtlas and the already established boundedness of the density class. -/
def sobolevBoundedDomainCLM {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m) :
    W^{m,2}(ℝ^n) →L[ℝ] DerivLp n ∞ Set.univ :=
  (wkpBaseCoordinateCLM (n := n) (m := m) (p := 2) (Ω := Set.univ)).liftLpExponent (q := ∞) (sobolevBoundedBase_memLp hm)

def sobolevBoundedBaseCLM {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m) :
    W^{m,2}(ℝ^n) →L[ℝ] Lp ℝ ∞ (volume : Measure (Point n)) :=
  (wholeSpaceRowCLM ∞).comp (sobolevBoundedDomainCLM hm)

theorem sobolevBoundedBaseCLM_ae {n m : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m)
    (R : W^{m,2}(ℝ^n)) : (sobolevBoundedBaseCLM hm R : Point n → ℝ) =ᵐ[volume] baseRepresentative R := by
  have hp := wholeSpaceRowCLM_ae ∞ (sobolevBoundedDomainCLM hm R)
  have he := (wkpBaseCoordinateCLM (n := n) (m := m) (p := 2) (Ω := Set.univ)).coeFn_liftLpExponent (q := ∞) (sobolevBoundedBase_memLp hm) R
  change (wholeSpaceRowCLM ∞ (sobolevBoundedDomainCLM hm R) : Point n → ℝ) =ᵐ[volume] _
  apply hp.trans
  simpa only [sobolevBoundedDomainCLM, domainMeasure, Measure.restrict_univ,
    wkpBaseCoordinateCLM_apply, baseRepresentative] using he

/-- Sobolev data carry compatible bounded homogeneous graphs at EVERY lower
order. The threshold is never incorrectly imposed on the lower order. -/
def sobolevHomogeneousCLM {n m s : ℕ} [NeZero n] (hm : (n : ℝ) < 2 * m) (hs : s ≤ m) :
    W^{m,2}(ℝ^n) →L[ℝ] VelocitySpace n s ℝ :=
  ((sobolevBoundedBaseCLM hm).prod
    (ContinuousLinearMap.pi (fun a : Fin s → Fin n =>
      (wholeSpaceRowCLM 2).comp (wkpCoordinateCLM (derivIndexOfList (List.ofFn a) (by simpa using hs)))))).codRestrict
    (graph n s ℝ) (fun R => by
      apply (mem_graph_iff_weak _).mpr
      intro a
      apply VectorValued.hasWeakDerivativeOn_real_iff.mpr
      apply (R.property.hasWeakDerivativeOn_list (List.ofFn a) (by simpa using hs)).congr_ae
      · simpa only [domainMeasure, Measure.restrict_univ, baseRepresentative, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, wkpCoordinateCLM_apply] using (sobolevBoundedBaseCLM_ae hm R).symm
      · simpa only [domainMeasure, Measure.restrict_univ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, wkpCoordinateCLM_apply] using
          (wholeSpaceRowCLM_ae 2 (R.val (derivIndexOfList (List.ofFn a) (by simpa using hs)))).symm)

/-- Every top word in a reduced graph remains bounded by the original full norm. -/
theorem sobolevHomogeneousCLM_top_bound {n m s : ℕ} [NeZero n]
    (hm : (n : ℝ) < 2 * m) (hs : s ≤ m) (R : W^{m,2}(ℝ^n)) (a : Fin s → Fin n) :
    ‖(sobolevHomogeneousCLM hm hs R).val.2 a‖ ≤ ‖R‖ := by
  change ‖wholeSpaceRowCLM 2 (R.val (derivIndexOfList (List.ofFn a) (by simpa using hs)))‖ ≤ ‖R‖
  exact (Lp.compMeasurePreservingₗᵢ ℝ id _).norm_map _ |>.le.trans (PiLp.norm_apply_le R.val _)

/-- Bounded gradients of high-regularity Sobolev data carry all the reduced
homogeneous orders needed in the density commutator. -/
def sobolevGradientHomogeneousCLM {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs : s ≤ k) (i : Fin n) :
    W^{k+1,2}(ℝ^n) →L[ℝ] VelocitySpace n s ℝ :=
  (sobolevHomogeneousCLM hk hs).comp (partialDerivCLM i)

theorem sobolevGradientHomogeneousCLM_top_bound {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs : s ≤ k) (i : Fin n)
    (R : W^{k+1,2}(ℝ^n)) (a : Fin s → Fin n) :
    ‖(sobolevGradientHomogeneousCLM hk hs i R).val.2 a‖ ≤ ‖R‖ :=
  (sobolevHomogeneousCLM_top_bound hk hs (partialDerivCLM i R) a).trans (norm_partialDeriv_le i R)

/-- All reduced gradient graphs retain the SAME original weak gradient class. -/
theorem sobolevGradientHomogeneousCLM_base {n k s : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * k) (hs : s ≤ k) (i : Fin n) (R : W^{k+1,2}(ℝ^n)) :
    (sobolevGradientHomogeneousCLM hk hs i R).val.1 =
      homogeneousGradientBaseCLM hk i (densityHomogeneousClass (by push_cast; linarith) R) := by
  have hm : (n : ℝ) < 2 * (k + 1 : ℕ) := by push_cast; linarith
  let V := densityHomogeneousClass hm R
  have hp : HasWeakDerivativeOn Set.univ [i] (baseRepresentative R)
      (baseRepresentative (partialDerivCLM i R)) := by
    rw [baseRepresentative_partialDerivCLM]
    exact R.property.hasWeakDerivativeOn_first (Nat.succ_pos k) i
  have hb : (baseRepresentative R) =ᵐ[domainMeasure n Set.univ] V.val.1 := by
    change baseRepresentative R =ᵐ[domainMeasure n Set.univ] densityBoundedClass hm R
    simpa only [domainMeasure, Measure.restrict_univ] using densityBoundedClass_ae hm R
  have hg : baseRepresentative (partialDerivCLM i R) =ᵐ[domainMeasure n Set.univ]
      (sobolevGradientHomogeneousCLM hk hs i R).val.1 := by
    change baseRepresentative (partialDerivCLM i R) =ᵐ[domainMeasure n Set.univ] sobolevBoundedBaseCLM hk (partialDerivCLM i R)
    simpa only [domainMeasure, Measure.restrict_univ] using
      (sobolevBoundedBaseCLM_ae hk (partialDerivCLM i R)).symm
  apply Lp.ext
  simpa only [domainMeasure, Measure.restrict_univ] using
    (hp.congr_ae hb hg).unique_ae isOpen_univ (homogeneousGradientBaseCLM_weak hk i V)

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.sobolevBoundedBaseCLM_ae
#print axioms EAS.HomogeneousInterpolation.sobolevHomogeneousCLM
#print axioms EAS.HomogeneousInterpolation.sobolevHomogeneousCLM_top_bound
#print axioms EAS.HomogeneousInterpolation.sobolevGradientHomogeneousCLM_top_bound

#print axioms EAS.HomogeneousInterpolation.sobolevGradientHomogeneousCLM_base
