import EASD.AdvectionWeak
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
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

def advAxis (hk : (n : ℝ) < 2 * k) (U V : VField n k) (j : Fin n) : VelocitySpace n k ℝ :=
  ∑ i : Fin n, (⟨advScalarRows hk i (mapHomogeneous (EuclideanSpace.proj i) U)
      (mapHomogeneous (EuclideanSpace.proj j) V), advScalar_mem hk i _ _⟩ : VelocitySpace n k ℝ)

theorem advAxis_base (U V : VField n k) (j : Fin n) :
    (advAxis hk U V j).val.1 = (EuclideanSpace.proj j : Pt n →L[ℝ] ℝ).compLp (advBase hk U V) := by
  obtain ⟨v,_,hv,hV⟩ := velocity_regular_representative (r := 1) (velocityExponent hk) V
  let L := (EuclideanSpace.proj j : Pt n →L[ℝ] ℝ)
  let W := mapHomogeneous L V
  let P := fun i : Fin n => mapHomogeneous (EuclideanSpace.proj i) U
  have he : ⇑W.val.1 =ᵐ[volume] L ∘ v :=
    (L.coeFn_compLp' V.val.1).trans (hV.fun_comp L)
  have hc : ContDiff ℝ 1 v := by simpa using hv
  have hi (i : Fin n) : ⇑(advScalarRows hk i (P i) W).1 =ᵐ[volume]
      fun x => U.val.1 x i * L (partialDeriv i v x) := by
    have hh := L.iteratedPartialDeriv_comp (k := 1) hv [i] le_rfl
    change partialDeriv i (L ∘ v) = L ∘ partialDeriv i v at hh
    have hu : ⇑(P i).val.1 =ᵐ[volume] fun x => U.val.1 x i :=
      (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).coeFn_compLp U.val.1
    filter_upwards [advScalar_base hk i (P i) W (L.contDiff.comp hc) he, hu] with x hx hy
    rw [hx, hy, hh]
    rfl
  change homogeneousBaseVolumeCLM (advAxis hk U V j) = L.compLp (advBase hk U V)
  rw [advAxis, map_sum]
  apply Lp.ext
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.mpr hi, L.coeFn_compLp (advBase hk U V), advBase_ae hk U V v hc hV]
    with x hx hy hz
  rw [hy,hz,vectorAdvection,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact hx i

theorem advection_regular : AdvectionRegular hk := by
  intro U V a
  let S := advAxis hk U V
  have he := assembleAxes_base (advBase hk U V) S (advAxis_base hk U V)
  have hw := (mem_graph_iff_weak (assembleAxes S).val).mp (assembleAxes S).property a
  rw [he] at hw
  exact ⟨_,hw⟩

end
end EAS.Mild
#print axioms EAS.Mild.advAxis
#print axioms EAS.Mild.advAxis_base
#print axioms EAS.Mild.advection_regular