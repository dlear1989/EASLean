import EASD.MildFluxPartial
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


theorem density_heat_ae (ht : 0 < t) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) :
    ⇑(massClass (freeOp n k t (densitySource hk u s)).1) =ᵐ[volume]
      -physicalDiv t (u s).1 (u s).2 := by
  let M := (ContinuousLinearMap.fst ℝ _ _).comp (observe n k)
  exact @path_mass_sum n T (StateSpace n k) _ (stateNormed n k)
    (M.comp (freeOp n k t))
    (fun i => derivativePath (stateProduct (stateFlux hk i) u u) [i]) s
    (fun i x => PDE.partialDeriv i (gaussianFlow t
      (fun y => massClass (u s).1 y • (u s).2.val.1 y)) x i)
    (flux_partial hk ht hu s)

theorem density_div_eq (ht : 0 < t) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) :
    -densityDivHeat hk ht (u s).1 (u s).2 = (freeOp n k t (densitySource hk u s)).1 := by
  apply density_ext
  apply Lp.ext
  refine EventuallyEq.trans ?_ (density_heat_ae hk ht hu s).symm
  change ⇑(massMap (-densityDivHeat hk ht (u s).1 (u s).2)) =ᵐ[volume] _
  rw [map_neg]
  exact (Lp.coeFn_neg _).trans (densityDivHeat_ae hk ht _ _).neg

theorem density_kernel_eq (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) {r : ℝ} (hr : 0 < r) :
    ((easKernel hk0 hk hs hd hε).op r (u s) (u s)).1 =
      (freeOp n k (ε*r) (densitySource hk u s)).1 := by
  have h := mixedKernel_apply hk0 hk hs hd
    (advected hk (advectionLift hk (advection_regular hk))) hε hr (u s) (u s)
  refine (congrArg Prod.fst h).trans ?_
  exact density_div_eq hk (mul_pos hε hr) hu s

end
end EAS.Mild
#print axioms EAS.Mild.density_div_eq
#print axioms EAS.Mild.density_heat_ae
#print axioms EAS.Mild.density_kernel_eq

