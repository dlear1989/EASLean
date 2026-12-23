import EASD.HeatPartialContinuity
open MeasureTheory EAS.MixedSobolev HeatEquation.WholeSpace Filter Set
open scoped ENNReal Topology
namespace EAS.Mild
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]


theorem div_continuous (hp : p ≠ ∞) :
    Continuous (fun z : PosTime × HeatLp n p (Point n) => heatDiv n p z.1.property z.2) := by
  simp only [heatDiv, sum_apply, ContinuousLinearMap.comp_apply]
  apply continuous_finsetSum
  intro i _
  exact ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).compLpL p
    (volume : Measure (Point n))).continuous.comp (partial_continuous hp i)

open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
local notation "Pt" => EAS.MixedSobolev.Point

theorem sobolevDiv_continuous (hp : p ≠ ∞) (m : ℕ) :
    Continuous (fun z : PosTime × W^{m,p}(ℝ^n; Pt n) => sobolevDivHeat n m p z.1.property z.2) := by
  apply continuous_induced_rng.mpr
  have hc : Continuous (fun z : PosTime × W^{m,p}(ℝ^n; Pt n) =>
      fun a : DerivIndex n m => (sobolevDivHeat n m p z.1.property z.2).val a) := by
    apply continuous_pi
    intro a
    have hu := (VectorValued.coordinateCLM (p := p) (Ω := ⊤) (F := Pt n) a).continuous
    have hv := (toVolume.continuous.comp hu).comp (continuous_snd (X := PosTime))
    have hw := (div_continuous (n := n) hp).comp (continuous_fst.prodMk hv)
    exact toDomain.continuous.comp hw
  exact (PiLp.homeomorph p (fun _ : DerivIndex n m => DomainLp n p ℝ)).symm.continuous.comp hc

end
end EAS.Mild
#print axioms EAS.Mild.div_continuous
#print axioms EAS.Mild.sobolevDiv_continuous