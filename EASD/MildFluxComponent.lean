import EASD.MildStrongKernel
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

def fluxH (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] W^{k,2}(ℝ^n; ℝ) :=
  @post (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; Pt n)) (W^{k,2}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (VectorValued.mapCLM (EuclideanSpace.proj i)) (densityFluxHmCLM hk (Nat.le_succ k))

def fluxW (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] W^{1,1}(ℝ^n; ℝ) :=
  @post (DensitySpace n k) (VField n k) (W^{1,1}(ℝ^n; Pt n)) (W^{1,1}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (VectorValued.mapCLM (EuclideanSpace.proj i)) (densityFluxCLM (velocityExponent hk))

theorem flux_mem (i : Fin n) (R : DensitySpace n k) (U : VField n k) :
    (fluxH hk i R U, fluxW hk i R U) ∈ densityGraph n k := by
  apply (mem_densityGraph_iff_ae _).mpr
  have hh := VectorValued.mapCLM_apply_ae (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
    (densityFluxHmCLM hk (Nat.le_succ k) R U) (baseIndex n k)
  have hw := VectorValued.mapCLM_apply_ae (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
    (densityFluxCLM (velocityExponent hk) R U) (baseIndex n 1)
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hh hw ⊢
  refine hh.trans (EventuallyEq.trans ?_ hw.symm)
  exact (densityFlux_Hm_W11_compatible hk (Nat.le_succ k) (velocityExponent hk) R U).mono
    fun _ h => congrArg (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ) h

def fluxComponent (hk : (n : ℝ) < 2 * k) (i : Fin n) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] DensitySpace n k :=
  @pairedBilinear (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; ℝ)) (W^{1,1}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (fluxH hk i) (fluxW hk i) (densityGraph n k) (flux_mem hk i)

theorem fluxComponent_ae (i : Fin n) (R : DensitySpace n k) (U : VField n k) :
    ⇑(massClass (fluxComponent hk i R U)) =ᵐ[volume] fun x => massClass R x * U.val.1 x i := by
  have hw := VectorValued.mapCLM_apply_ae (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
    (densityFluxCLM (velocityExponent hk) R U) (baseIndex n 1)
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at hw
  refine (massClass_ae _).trans (hw.trans ?_)
  filter_upwards [densityFlux_base_ae (velocityExponent hk) R U,massClass_ae R] with x hx hr
  rw [hx,hr]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.fluxH
#print axioms EAS.Mild.fluxW
#print axioms EAS.Mild.flux_mem
#print axioms EAS.Mild.fluxComponent
#print axioms EAS.Mild.fluxComponent_ae