import EASD.HeatDivWeak
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued PDE
open scoped ENNReal Sobolev
local notation "Pt" => EAS.MixedSobolev.Point
namespace EAS.Mild
noncomputable section
variable {n m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

abbrev DomainLp (n : ℕ) (p : ℝ≥0∞) (F : Type*) [NormedAddCommGroup F] :=
  Lp F p (domainMeasure n (Set.univ : Set (Pt n)))

def toVolume : DomainLp n p F →ₗᵢ[ℝ] HeatLp n p F :=
  Lp.compMeasurePreservingₗᵢ ℝ id (show MeasurePreserving (id : Pt n → Pt n)
    volume (domainMeasure n Set.univ) from by
      simpa only [domainMeasure, Measure.restrict_univ] using MeasurePreserving.id volume)

def toDomain : HeatLp n p F →ₗᵢ[ℝ] DomainLp n p F :=
  Lp.compMeasurePreservingₗᵢ ℝ id (show MeasurePreserving (id : Pt n → Pt n)
    (domainMeasure n Set.univ) volume from by
      simpa only [domainMeasure, Measure.restrict_univ] using MeasurePreserving.id volume)

omit [CompleteSpace F] in
theorem toVolume_ae (f : DomainLp n p F) : ⇑(toVolume f) =ᵐ[volume] f :=
  Lp.coeFn_compMeasurePreserving f _

omit [CompleteSpace F] in
theorem toDomain_ae (f : HeatLp n p F) : ⇑(toDomain f) =ᵐ[volume] f := by
  have he : ⇑(toDomain f) =ᵐ[domainMeasure n Set.univ] f :=
    Lp.coeFn_compMeasurePreserving f _
  simpa only [domainMeasure, Measure.restrict_univ] using he

def domainOp (L : HeatLp n p F →L[ℝ] HeatLp n p G) : DomainLp n p F →L[ℝ] DomainLp n p G :=
  toDomain.toContinuousLinearMap.comp (L.comp toVolume.toContinuousLinearMap)

omit [CompleteSpace F] [CompleteSpace G] in
theorem domainOp_bound (L : HeatLp n p F →L[ℝ] HeatLp n p G) (f : DomainLp n p F) :
    ‖domainOp L f‖ ≤ ‖L‖ * ‖f‖ := by
  change ‖toDomain (L (toVolume f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  simpa only [LinearIsometry.norm_map] using L.le_opNorm (toVolume f)

def PreservesWeak (L : HeatLp n p F →L[ℝ] HeatLp n p G) : Prop :=
  ∀ (α : List (Fin n)) (f g : HeatLp n p F), VectorValued.HasWeakDerivativeOn ⊤ α f g →
    VectorValued.HasWeakDerivativeOn ⊤ α (L f) (L g)

theorem domainOp_weak {L : HeatLp n p F →L[ℝ] HeatLp n p G} (h : PreservesWeak L)
    {α : List (Fin n)} {f g : DomainLp n p F} (hw : VectorValued.HasWeakDerivativeOn ⊤ α f g) :
    VectorValued.HasWeakDerivativeOn ⊤ α (domainOp L f) (domainOp L g) := by
  have hh := h α (toVolume f) (toVolume g) (hw.congr_ae
    (by simpa [domainMeasure] using (toVolume_ae f).symm)
    (by simpa [domainMeasure] using (toVolume_ae g).symm))
  change VectorValued.HasWeakDerivativeOn ⊤ α (toDomain (L (toVolume f))) (toDomain (L (toVolume g)))
  exact hh.congr_ae (by simpa [domainMeasure] using (toDomain_ae (L (toVolume f))).symm)
    (by simpa [domainMeasure] using (toDomain_ae (L (toVolume g))).symm)

end
end EAS.Mild
#print axioms EAS.Mild.toVolume
#print axioms EAS.Mild.toDomain
#print axioms EAS.Mild.toVolume_ae
#print axioms EAS.Mild.toDomain_ae
#print axioms EAS.Mild.domainOp
#print axioms EAS.Mild.domainOp_bound
#print axioms EAS.Mild.domainOp_weak