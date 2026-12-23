import EASD.ViscousFamilyDrift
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

def tailMass (R : ℝ) (f : Pt n → ℝ) := ∫ x, (1-radialCutoff R x)*|f x|

theorem radial_norm (R : ℝ) (x : Pt n) : ‖radialCutoff R x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (radialCutoff_nonneg R x)]
  exact radialCutoff_le_one R x

theorem inside_integrable (R : ℝ) {f : Pt n → ℝ} (hi : Integrable f) :
    Integrable (fun x => radialCutoff R x * f x) :=
  hi.bdd_mul (radialCutoff_contDiff R).continuous.aestronglyMeasurable
    (Eventually.of_forall (radial_norm R))

theorem tail_integrable (R : ℝ) {f : Pt n → ℝ} (hi : Integrable f) :
    Integrable (fun x => (1-radialCutoff R x)*|f x|) := by
  simp only [sub_mul,one_mul]
  exact hi.abs.sub (inside_integrable R hi.abs)

theorem tail_eq (R : ℝ) {f : Pt n → ℝ} (hi : Integrable f) :
    tailMass R f = (∫ x, |f x|) - insideMass R (fun x => |f x|) := by
  unfold tailMass insideMass
  simp only [sub_mul,one_mul]
  exact integral_sub hi.abs (inside_integrable R hi.abs)

theorem tail_zero {f : Pt n → ℝ} (hi : Integrable f) :
    Tendsto (fun l : ℕ => tailMass ((l:ℝ)+1) f) atTop (𝓝 0) := by
  simp_rw [tail_eq _ hi,insideMass]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∫ x, |f x|)).sub (PDE.Analysis.tendsto_integral_radialCutoff_mul hi.abs)

theorem tail_compare (R : ℝ) {f g : Pt n → ℝ} {u v : Mass n}
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) :
    tailMass R f ≤ tailMass R g + ‖u-v‖ := by
  have hf := (density_L1_representative _ _ hu).1
  have hg := (density_L1_representative _ _ hv).1
  have hh := density_L1_representative (u-v) (f-g) ((Lp.coeFn_sub _ _).trans (hu.sub hv))
  unfold tailMass
  rw [← hh.2,← integral_add (tail_integrable R hg) hh.1.abs]
  apply integral_mono (tail_integrable R hf) ((tail_integrable R hg).add hh.1.abs)
  intro x
  simp only [Pi.add_apply,Pi.sub_apply]
  have ha := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (f x) (g x))
    (sub_nonneg.mpr (radialCutoff_le_one R x))
  nlinarith [mul_nonneg (radialCutoff_nonneg R x) (abs_nonneg (f x - g x))]

end
end EAS.Mild
#print axioms EAS.Mild.radial_norm
#print axioms EAS.Mild.inside_integrable
#print axioms EAS.Mild.tail_integrable
#print axioms EAS.Mild.tail_eq
#print axioms EAS.Mild.tail_zero
#print axioms EAS.Mild.tail_compare

