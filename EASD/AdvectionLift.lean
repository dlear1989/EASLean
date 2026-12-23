import EASD.AdvectionBase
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

def AdvectionRegular (hk : (n : ℝ) < 2 * k) : Prop :=
  ∀ (U V : VField n k) (a : Fin k → Fin n),
    ∃ g : HeatLp n 2 (Pt n), VectorValued.HasWeakDerivativeOn ⊤
      (List.ofFn a) (advBase hk U V) g

def lowerBase : LowerField n k →L[ℝ] HeatLp n ∞ (Pt n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph n k (Pt n)).subtypeL

theorem advection_range (h : AdvectionRegular hk) (U V : VField n k) :
    ∃ W : LowerField n k, lowerBase W = advBase hk U V := by
  choose g hg using h U V
  exact ⟨⟨(advBase hk U V,g), (mem_graph_iff_weak _).mpr hg⟩,rfl⟩

def advectionLift (hk : (n : ℝ) < 2 * k) (h : AdvectionRegular hk) : Advection n k :=
  closedGraphBilinearLift (advBase hk) lowerBase velocity_base_injective (advection_range hk h)

theorem advectionLift_ae (h : AdvectionRegular hk) (U V : VField n k)
    (v : Pt n → Pt n) (hv : ContDiff ℝ 1 v) (he : ⇑V.val.1 =ᵐ[volume] v) :
    ⇑(advectionLift hk h U V).val.1 =ᵐ[volume] vectorAdvection U.val.1 v := by
  change ⇑(lowerBase (advectionLift hk h U V)) =ᵐ[volume] _
  have hh : lowerBase (advectionLift hk h U V) = advBase hk U V :=
    closedGraphBilinearLift_base (advBase hk) lowerBase velocity_base_injective (advection_range hk h) U V
  rw [hh]
  exact advBase_ae hk U V v hv he

theorem advected_physical (h : AdvectionRegular hk) (t : PosTime) (U V : VField n k)
    (v : Pt n → Pt n) (hv : ContDiff ℝ 1 v) (he : ⇑V.val.1 =ᵐ[volume] v) :
    ⇑((advected hk (advectionLift hk h)).op t U V).val.1 =ᵐ[volume]
      gaussianFlow t.val (vectorAdvection U.val.1 v) := by
  rw [← heat_congr t.property (advectionLift_ae hk h U V v hv he)]
  exact advected_ae hk _ t U V

end
end EAS.Mild
#print axioms EAS.Mild.AdvectionRegular
#print axioms EAS.Mild.lowerBase
#print axioms EAS.Mild.advection_range
#print axioms EAS.Mild.advectionLift
#print axioms EAS.Mild.advectionLift_ae
#print axioms EAS.Mild.advected_physical