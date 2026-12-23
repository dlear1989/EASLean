import EASD.HeatSobolevLift
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued PDE
open scoped ENNReal Sobolev
local notation "Pt" => EAS.MixedSobolev.Point
namespace EAS.Mild
noncomputable section
variable {n m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

theorem heat_preserves (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ht : 0 < t) :
    PreservesWeak (heatCLM n p F ht) :=
  fun _ u v h => heatCLM_weak ht u v h

theorem heatDiv_preserves (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : 0 < t) :
    PreservesWeak (heatDiv n p ht) := by
  intro α u v h
  have hh := smooth_div_weak (contDiff_gaussianFlow ht Fact.out (Lp.memLp u))
    (contDiff_gaussianFlow ht Fact.out (Lp.memLp v))
    (heat_weak ht (Lp.memLp u) (Lp.memLp v) h) Finset.univ
  apply hh.congr_ae
  · simpa [domainMeasure] using (heatDiv_ae n p ht u).symm
  · simpa [domainMeasure] using (heatDiv_ae n p ht v).symm

def sobolevHeat (n m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ht : 0 < t) :=
  sobolevMap m (heat_preserves n p F ht)

def sobolevDivHeat (n m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : 0 < t) :=
  sobolevMap m (heatDiv_preserves n p ht)

theorem sobolevHeat_ae (ht : 0 < t) (U : W^{m,p}(ℝ^n; F)) (a : DerivIndex n m) :
    ⇑((sobolevHeat n m p F ht U).val a) =ᵐ[volume] gaussianFlow t (U.val a) := by
  rw [← heat_congr ht (toVolume_ae (U.val a))]
  exact (sobolevMap_ae (heat_preserves n p F ht) U a).trans (heat_ae n p F ht _)

theorem sobolevDivHeat_ae (ht : 0 < t) (U : W^{m,p}(ℝ^n; Pt n)) (a : DerivIndex n m) :
    ⇑((sobolevDivHeat n m p ht U).val a) =ᵐ[volume]
      fun x => ∑ i : Fin n, partialDeriv i (gaussianFlow t (U.val a)) x i := by
  rw [← heat_congr ht (toVolume_ae (U.val a))]
  exact (sobolevMap_ae (heatDiv_preserves n p ht) U a).trans (heatDiv_ae n p ht _)

theorem sobolevHeat_norm (n m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), ‖sobolevHeat n m p F ht‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := heat_norm n p F
  exact ⟨C,hC,fun ht => (sobolevMap_norm m (heat_preserves n p F ht)).trans (h ht)⟩

theorem sobolevDivHeat_norm (n m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t),
      ‖sobolevDivHeat n m p ht‖ ≤ C * t ^ (-(1/2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := heatDiv_norm n p
  exact ⟨C,hC,fun ht => (sobolevMap_norm m (heatDiv_preserves n p ht)).trans (h ht)⟩

end
end EAS.Mild
#print axioms EAS.Mild.heat_preserves
#print axioms EAS.Mild.heatDiv_preserves
#print axioms EAS.Mild.sobolevHeat
#print axioms EAS.Mild.sobolevDivHeat
#print axioms EAS.Mild.sobolevHeat_ae
#print axioms EAS.Mild.sobolevDivHeat_ae
#print axioms EAS.Mild.sobolevHeat_norm
#print axioms EAS.Mild.sobolevDivHeat_norm