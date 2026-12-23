import EASD.HeatPaired
import EASD.HeatDifference
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

omit [NeZero n] in
theorem velocityExponent (hk : (n : ℝ) < 2 * k) :
    (n : ℝ) < 2 * (((k+1 : ℕ) : ℝ) - 1) := by push_cast; linarith only [hk]

def propagatedHm (hk : (n : ℝ) < 2 * k) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] W^{k,2}(ℝ^n; ℝ) :=
  @post (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; Pt n)) (W^{k,2}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (sobolevDivHeat n k 2 ht) (densityFluxHmCLM hk (Nat.le_succ k))

def propagatedW11 (hk : (n : ℝ) < 2 * k) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] W^{1,1}(ℝ^n; ℝ) :=
  @post (DensitySpace n k) (VField n k) (W^{1,1}(ℝ^n; Pt n)) (W^{1,1}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (sobolevDivHeat n 1 1 ht) (densityFluxCLM (velocityExponent hk))

theorem propagated_mem (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    (propagatedHm hk ht R U, propagatedW11 hk ht R U) ∈ densityGraph n k := by
  apply (mem_densityGraph_iff_ae _).mpr
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
  have h := densityFlux_Hm_W11_compatible hk (Nat.le_succ k) (velocityExponent hk) R U
  have he := sobolevDivHeat_ae ht (densityFluxHmCLM hk (Nat.le_succ k) R U) (baseIndex n k)
  rw [heat_congr ht h] at he
  exact he.trans (sobolevDivHeat_ae ht (densityFluxCLM (velocityExponent hk) R U)
    (baseIndex n 1)).symm

def densityDivHeat (hk : (n : ℝ) < 2 * k) (ht : 0 < t) :
    DensitySpace n k →L[ℝ] VField n k →L[ℝ] DensitySpace n k :=
  @pairedBilinear (DensitySpace n k) (VField n k) (W^{k,2}(ℝ^n; ℝ)) (W^{1,1}(ℝ^n; ℝ))
    _ (Submodule.normedSpace (densityGraph n k)) _ _ _ _ _ _
    (propagatedHm hk ht) (propagatedW11 hk ht) (densityGraph n k) (propagated_mem hk ht)

theorem densityDivHeat_ae (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(massClass (densityDivHeat hk ht R U)) =ᵐ[volume] physicalDiv t R U := by
  have he := sobolevDivHeat_ae ht (densityFluxCLM (velocityExponent hk) R U) (baseIndex n 1)
  have hg : (fun x => densityBase 1 R.val.2 x • U.val.1 x) =ᵐ[volume]
      (fun x => massClass R x • U.val.1 x) := by
    filter_upwards [massClass_ae R] with x hx
    rw [hx]
    rfl
  rw [heat_congr ht ((densityFlux_base_ae (velocityExponent hk) R U).trans hg)] at he
  exact (massClass_ae _).trans he

end
end EAS.Mild
#print axioms EAS.Mild.velocityExponent
#print axioms EAS.Mild.propagatedHm
#print axioms EAS.Mild.propagatedW11
#print axioms EAS.Mild.propagated_mem
#print axioms EAS.Mild.densityDivHeat
#print axioms EAS.Mild.densityDivHeat_ae