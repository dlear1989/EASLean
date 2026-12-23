import EASD.MildInitialSign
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


variable [NeZero n] {T ε σ : ℝ} (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T)

def field (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k)
    (u : Path (StateSpace n (k+1)) T) := (curve_velocity hT hk u).choose

structure Pointwise (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k) (σ ε : ℝ)
    (u : Path (StateSpace n (k+1)) T) where
  R : Pt n × ℝ → ℝ
  smooth : ContDiff ℝ 3 R
  repR : ∀ t ∈ Icc 0 T, ⇑(massClass (curve hT u t).1) =ᵐ[volume] (fun x => R (x,t))
  density : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => R (x,s))
    (densityScalarEvolution ε (fun y => R (y,t)) (field hT hk u t)
      (PDE.divergence (field hT hk u t)) x) t
  velocity : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => field hT hk u s x)
    (ε • Δ (field hT hk u t) x - fderiv ℝ (field hT hk u t) x (field hT hk u t x) +
      physicalAlignment σ (fun y => R (y,t)) (field hT hk u t) x) t

def toSlab (q : Pointwise hT hk σ ε u) (hp : NonnegativeData (u ⟨0,le_rfl,hT⟩)) :
    Slab n k σ ε T where
  U t := (curve hT u t).2
  S t := densityHGraphCLM (curve hT u t).1
  r t := massClass (curve hT u t).1
  g t := gradientClass (curve hT u t).1
  R := q.R
  u := field hT hk u
  cu := (curve_components hT u).1.continuousOn
  cs := (curve_components hT u).2.1.continuousOn
  cr := (curve_components hT u).2.2.1.continuousOn
  cg := (curve_components hT u).2.2.2.continuousOn
  smooth := q.smooth
  joint := (curve_velocity hT hk u).choose_spec.1.continuousOn
  space t _ := (curve_velocity hT hk u).choose_spec.2.1 t
  repU t _ := (curve_velocity hT hk u).choose_spec.2.2 t
  repR := q.repR
  repS _ _ := mass_base _
  repG t ht := gradient_slice _ t q.smooth (q.repR t (Ioo_subset_Icc_self ht))
  initial := initial_nonnegative hT q.smooth.continuous (q.repR 0 ⟨le_rfl,hT⟩) hp
  density := q.density
  velocity := q.velocity

theorem toSlab_realizes (q : Pointwise hT hk σ ε u) (hp : NonnegativeData (u ⟨0,le_rfl,hT⟩)) :
    Realizes (toSlab hT hk u q hp) u := by
  intro t
  have he := curve_apply hT u t
  exact ⟨congrArg Prod.snd he,congrArg (fun z : StateSpace n (k+1) => densityHGraphCLM z.1) he,
    congrArg (fun z : StateSpace n (k+1) => massClass z.1) he,congrArg (fun z : StateSpace n (k+1) => gradientClass z.1) he⟩

end
end EAS.Mild
#print axioms EAS.Mild.field
#print axioms EAS.Mild.Pointwise
#print axioms EAS.Mild.toSlab
#print axioms EAS.Mild.toSlab_realizes