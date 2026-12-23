import GeneralSplit
import EASD.HomogeneousSobolevInclusion

open MeasureTheory SobolevSpace TopologicalSpace
open scoped ENNReal Sobolev

namespace ReviewM2

/-- Existing EASD inclusion supplies the L-infinity weak gradient required by the
third clause of `frequency_decomposition` from a bounded homogeneous Sobolev datum. -/
theorem velocity_gradient_weak {n m : ℕ} [NeZero n]
    (hk : (n : ℝ) < 2 * (((m + 1 : ℕ) : ℝ) - 1))
    (U : EAS.MixedSobolev.VelocitySpace n (m + 1) ℝ) :
    ∃ g : Fin n → Lp ℝ ∞ (volume : Measure (EAS.MixedSobolev.Point n)),
      ∀ i, SobolevSpace.VectorValued.HasWeakDerivativeOn (⊤ : Opens (EAS.MixedSobolev.Point n))
        [i] U.val.1 (g i) := by
  obtain ⟨V, hV⟩ := EAS.MixedSobolev.exists_homogeneous_sobolev (n := n) (k := m + 1) (r := 1) hk U
  let hpres : MeasurePreserving (id : EAS.MixedSobolev.Point n → EAS.MixedSobolev.Point n)
      (volume : Measure (EAS.MixedSobolev.Point n)) (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      (MeasurePreserving.id (volume : Measure (EAS.MixedSobolev.Point n)))
  let g : Fin n → Lp ℝ ∞ (volume : Measure (EAS.MixedSobolev.Point n)) := fun i =>
    Lp.compMeasurePreserving id hpres
      (V.val (SobolevSpace.GraphSpace.firstDerivIndex n 1 (by norm_num) i))
  refine ⟨g, fun i => ?_⟩
  have hw := V.property.hasWeakDerivativeOn_first (n := n) (k := 1) (p := ∞) (Ω := Set.univ)
    (by norm_num : 0 < 1) i
  have hbase : ((V.val (SobolevSpace.GraphSpace.baseIndex n 1) : ℝ^n → ℝ))
      =ᵐ[domainMeasure n Set.univ] (U.val.1 : ℝ^n → ℝ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hV
  have hg : ((V.val (SobolevSpace.GraphSpace.firstDerivIndex n 1 (by norm_num) i) : ℝ^n → ℝ))
      =ᵐ[domainMeasure n Set.univ] (g i : ℝ^n → ℝ) := by
    have hcomp := Lp.coeFn_compMeasurePreserving
      (V.val (SobolevSpace.GraphSpace.firstDerivIndex n 1 (by norm_num) i)) hpres
    have hcomp' : ((g i : ℝ^n → ℝ)) =ᵐ[domainMeasure n Set.univ]
        (fun x => (V.val (SobolevSpace.GraphSpace.firstDerivIndex n 1 (by norm_num) i) :
          EAS.MixedSobolev.Point n → ℝ) x) := by
      dsimp [g]
      simpa [g, domainMeasure, Measure.restrict_univ, Function.comp_def] using hcomp
    exact hcomp'.symm
  have hscalar : SobolevSpace.HasWeakDerivativeOn (n := n) Set.univ [i]
      (U.val.1 : ℝ^n → ℝ) (g i : ℝ^n → ℝ) :=
    hw.congr_ae hbase hg
  exact (SobolevSpace.VectorValued.hasWeakDerivativeOn_real_iff).mpr hscalar

end ReviewM2

#print axioms ReviewM2.velocity_gradient_weak
