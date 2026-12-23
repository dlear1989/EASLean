import EASD.MildProduct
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



def densityCurve (hT : 0 ≤ T) (v : Path (StateSpace n m) T) (s : ℝ) :=
  densityHGraphCLM (curve hT v s).1

structure Evolution (hT : 0 ≤ T) (hk : (n : ℝ) < 2 * k) (σ ε : ℝ)
    (u : Path (StateSpace n (k+1)) T) (v : Path (StateSpace n ((k+1)+2)) T) : Prop where
  dt : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (densityCurve hT v) s
  density : ∀ s ∈ Ioo 0 T, RegularizedDensityPDE
    (densityVelocityCoefficients (orderBound hk) (curve hT u s).2)
    (densityCurve hT v s) (deriv (densityCurve hT v) s) (productCurve hT hk u s) ε
  velocity : ∀ s ∈ Ioo 0 T, PhysicalVelocityPDE (orderBound hk) σ
    (fun t => (curve hT u t).2) (densityCurve hT u s) s ε
  du : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (fun t => (curve hT u t).2) s

def toHigher (q : Pointwise hT hk σ ε u) (hp : NonnegativeData (u ⟨0,le_rfl,hT⟩))
    (v : Path (StateSpace n ((k+1)+2)) T)
    (he : ∀ t, observe n (k+1) (u t) = observe n ((k+1)+2) (v t))
    (hv : Evolution hT hk σ ε u v) : Higher hk (toSlab hT hk u q hp) where
  R := densityCurve hT v
  V := deriv (densityCurve hT v)
  Q := productCurve hT hk u
  cr := (curve_components hT v).2.1.continuousOn
  trace s _ := lower_density_of_observe (by omega : k+1 ≤ (k+1)+2) (he (projIcc 0 T hT s))
  dt s hs := (hv.dt s hs).hasDerivAt
  product s _ := productCurve_spec hT hk u s
  density := hv.density
  velocity := hv.velocity
  du := hv.du
  high s _ := ⟨(curve hT v s).2,congrArg Prod.snd (he (projIcc 0 T hT s))⟩

theorem realized_pair (q : Pointwise hT hk σ ε u) (hp : NonnegativeData (u ⟨0,le_rfl,hT⟩))
    (v : Path (StateSpace n ((k+1)+2)) T)
    (he : ∀ t, observe n (k+1) (u t) = observe n ((k+1)+2) (v t))
    (hv : Evolution hT hk σ ε u v) :
    ∃ p : Slab n k σ ε T, Nonempty (Higher hk p) ∧ Realizes p u :=
  ⟨toSlab hT hk u q hp,⟨toHigher hT hk u q hp v he hv⟩,toSlab_realizes hT hk u q hp⟩

end
end EAS.Mild
#print axioms EAS.Mild.densityCurve
#print axioms EAS.Mild.Evolution
#print axioms EAS.Mild.toHigher
#print axioms EAS.Mild.realized_pair