import EASD.MildHeatPartial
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
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


include hk in
theorem flux_mem_one (R : DensitySpace n k) (U : VField n k) :
    MemLp (fun x => massClass R x • U.val.1 x) 1 volume := by
  let V := densityFluxCLM (velocityExponent hk) R U
  have he := (fluxRow_ae 1 (baseIndex n 1) V).trans
    (densityFlux_base_ae (velocityExponent hk) R U)
  apply (Lp.memLp (fluxRow 1 (baseIndex n 1) V)).ae_eq
  refine he.trans ?_
  filter_upwards [massClass_ae R] with x hx
  rw [hx]
  rfl

theorem heat_flux_component (ht : 0 < t) (i : Fin n) (R : DensitySpace n k) (U : VField n k) :
    gaussianFlow t (massClass (fluxComponent hk i R U)) =
      fun x => gaussianFlow t (fun y => massClass R y • U.val.1 y) x i := by
  rw [heat_congr ht (fluxComponent_ae hk i R U)]
  funext x
  exact (gaussianFlow_component t le_rfl (flux_mem_one hk R U) x i).symm

end
end EAS.Mild
#print axioms EAS.Mild.flux_mem_one
#print axioms EAS.Mild.heat_flux_component

