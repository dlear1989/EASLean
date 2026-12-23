import EASD.HeatDensity
import EASD.MildForceOperator
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def physicalDiv (t : ℝ) (R : DensitySpace n k) (U : VField n k) (x : Pt n) :=
  ∑ i : Fin n, PDE.partialDeriv i
    (gaussianFlow t (fun y => massClass R y • U.val.1 y)) x i

theorem heatHm_base (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(heatHm hk (baseIndex n k) ht R U) =ᵐ[volume] physicalDiv t R U := by
  have he := @heatFlux_ae n k t (DensitySpace n k) (VField n k) _
    (Submodule.normedSpace (densityGraph n k)) _ _ 2 _ (baseIndex n k)
    (densityFluxHmCLM (k := k+1) hk (Nat.le_succ k)) ht R U
  have hg : (fun x => densityBase 2 R.val.1 x • U.val.1 x) =ᵐ[volume]
      (fun x => massClass R x • U.val.1 x) := by
    filter_upwards [mass_base R] with x hx
    rw [hx]
    rfl
  rw [heat_congr ht ((densityFluxHm_base_ae hk (Nat.le_succ k) R U).trans hg)] at he
  exact he

theorem heatW11_base (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(heatW11 hk (baseIndex n 1) ht R U) =ᵐ[volume] physicalDiv t R U := by
  have hk' : (n : ℝ) < 2 * (((k+1 : ℕ) : ℝ) - 1) := by push_cast; linarith only [hk]
  have he := @heatFlux_ae n 1 t (DensitySpace n k) (VField n k) _
    (Submodule.normedSpace (densityGraph n k)) _ _ 1 _ (baseIndex n 1)
    (densityFluxCLM (m := k) (k := k+1) hk') ht R U
  have hg : (fun x => densityBase 1 R.val.2 x • U.val.1 x) =ᵐ[volume]
      (fun x => massClass R x • U.val.1 x) := by
    filter_upwards [massClass_ae R] with x hx
    rw [hx]
    rfl
  rw [heat_congr ht ((densityFlux_base_ae hk' R U).trans hg)] at he
  exact he

theorem heatDensity_compatible (ht : 0 < t) (R : DensitySpace n k) (U : VField n k) :
    ⇑(heatHm hk (baseIndex n k) ht R U) =ᵐ[volume] ⇑(heatW11 hk (baseIndex n 1) ht R U) :=
  (heatHm_base hk ht R U).trans (heatW11_base hk ht R U).symm

end
end EAS.Mild
#print axioms EAS.Mild.physicalDiv
#print axioms EAS.Mild.heatHm_base
#print axioms EAS.Mild.heatW11_base
#print axioms EAS.Mild.heatDensity_compatible