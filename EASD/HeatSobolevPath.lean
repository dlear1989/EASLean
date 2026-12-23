import EASD.HeatPath
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.VectorValued PDE
open scoped ENNReal Sobolev
local notation "Pt" => EAS.MixedSobolev.Point
namespace EAS.Mild
noncomputable section
variable {n m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ}

def sobolevPath (U : W^{m,p}(ℝ^n; F)) (t : ℝ) :=
  if ht : 0 < t then sobolevHeat n m p F ht U else U

theorem sobolevPath_row (U : W^{m,p}(ℝ^n; F)) (a : DerivIndex n m) (t : ℝ) :
    (sobolevPath U t).val a = toDomain (heatPath (toVolume (U.val a)) t) := by
  by_cases ht : 0 < t
  · rw [sobolevPath, heatPath, dite_eq_left ht, dite_eq_left ht]
    rfl
  rw [sobolevPath, heatPath, dite_eq_right ht, dite_eq_right ht]
  apply Lp.ext
  have he := (toDomain_ae (toVolume (U.val a))).trans (toVolume_ae (U.val a))
  simpa only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using he.symm

theorem sobolevPath_continuous (hp : p ≠ ∞) (U : W^{m,p}(ℝ^n; F)) :
    Continuous (sobolevPath U) := by
  apply continuous_induced_rng.mpr
  apply (PiLp.homeomorph p (fun _ : DerivIndex n m => DomainLp n p F)).symm.continuous.comp
    (f := fun t a => (sobolevPath U t).val a)
  apply continuous_pi
  intro a
  simp_rw [sobolevPath_row]
  exact toDomain.continuous.comp (heatPath_continuous (finite_translation hp _))

theorem sobolevPath_norm (hp : p ≠ ∞) (U : W^{m,p}(ℝ^n; F)) (t : ℝ) :
    ‖sobolevPath U t‖ ≤ ‖U‖ := by
  change ‖(sobolevPath U t).val‖ ≤ ‖U.val‖
  apply PiLp.norm_mono
  intro a
  rw [sobolevPath_row, LinearIsometry.norm_map]
  exact (heatPath_norm (finite_translation hp _) t).trans_eq (toVolume.norm_map _)

end
end EAS.Mild
#print axioms EAS.Mild.sobolevPath
#print axioms EAS.Mild.sobolevPath_row
#print axioms EAS.Mild.sobolevPath_continuous
#print axioms EAS.Mild.sobolevPath_norm