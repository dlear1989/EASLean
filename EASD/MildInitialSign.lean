import EASD.MildGradient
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

def NonnegativeData (d : StateSpace n k) : Prop :=
  ∀ᵐ x ∂volume, 0 ≤ massClass d.1 x

theorem mollified_nonnegative (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)
    {d : StateSpace n k} (hd : NonnegativeData d) : NonnegativeData (mollifyState μ hδ d) := by
  let f := fun x => max (massClass d.1 x) 0
  have he : ⇑(massClass d.1) =ᵐ[volume] f := by
    filter_upwards [hd] with x hx
    exact (max_eq_left hx).symm
  have hh := convolution_congr (f := scaled μ δ) (ContinuousLinearMap.lsmul ℝ ℝ)
    EventuallyEq.rfl he
  unfold NonnegativeData
  filter_upwards [massClass_mollify μ hδ d.1] with x hx
  change 0 ≤ massClass (mollifyDensity μ hδ d.1) x
  rw [hx,show mollifyVector μ δ (massClass d.1) = mollifyVector μ δ f from hh]
  exact EAS.DensityApproximation.mollify_density_nonneg μ hδ f (fun _ => le_max_right _ _) x

variable {T : ℝ} (hT : 0 ≤ T) {u : Path (StateSpace n k) T}
include hT in
theorem initial_nonnegative {R : Pt n × ℝ → ℝ} (hc : Continuous R)
    (he : ⇑(massClass (curve hT u 0).1) =ᵐ[volume] fun x => R (x,0))
    (hp : NonnegativeData (u ⟨0,le_rfl,hT⟩)) (x : Pt n) : 0 ≤ R (x,0) := by
  have hh : curve hT u 0 = u ⟨0,le_rfl,hT⟩ := curve_apply hT u ⟨0,le_rfl,hT⟩
  rw [hh] at he
  have ha : (fun y => max (R (y,0)) 0) =ᵐ[volume] fun y => R (y,0) := by
    filter_upwards [hp,he] with y hy hey
    exact max_eq_left (hey ▸ hy)
  have hr : Continuous (fun y => R (y,0)) := hc.comp (continuous_id.prodMk continuous_const)
  exact max_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq ha (hr.max continuous_const) hr) x)

end
end EAS.Mild
#print axioms EAS.Mild.NonnegativeData
#print axioms EAS.Mild.mollified_nonnegative
#print axioms EAS.Mild.initial_nonnegative