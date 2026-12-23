import EASD.MildSpatialRows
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
variable {T ε σ : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k) (hk0 : 0 < k)
    (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) {δ : ℝ} (hδ : 0 < δ)



variable {u : Path (StateSpace n k) T}


variable (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u)) (q : Spatial u)

include hk hu q in
theorem higher_density_path (r : ℕ) :
    ∃ R : Path (DensitySpace n r) T, ∀ s, (R s).val.2 = (u s).1.val.2 := by
  let D := fun (s : Icc (0:ℝ) T) (i : DerivIndex n r) =>
    (derivativePath u i.toList s).1.val.1.val (baseIndex n k)
  have he (s : Icc (0:ℝ) T) (i : DerivIndex n r) :
      ⇑(D s i) =ᵐ[domainMeasure n univ] iteratedPartialDeriv i.toList (fun x => q.R x s) := by
    simpa only [domainMeasure,Measure.restrict_univ] using density_L2_row hk hu q s i.toList
  have hw (s : Icc (0:ℝ) T) : VectorValued.IsWkpOn (Ω := ⊤) (WithLp.toLp 2 (D s)) := by
    intro i
    apply (VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv (eval_spatial q.smoothR s)
      i.toList).congr_ae
    · have h := he s (baseIndex n r)
      rw [baseIndex_toList] at h
      exact h.symm
    · exact (he s i).symm
  let H := fun s => (⟨WithLp.toLp 2 (D s),hw s⟩ : W^{r,2}(ℝ^n; ℝ))
  have hg (s : Icc (0:ℝ) T) : (H s,(u s).1.val.2) ∈ densityGraph n r := by
    apply (mem_densityGraph_iff_ae _).mpr
    have hh := he s (baseIndex n r)
    rw [baseIndex_toList] at hh
    have hb := (q.repR s).symm.trans (massClass_ae (u s).1)
    apply hh.trans
    simp only [domainMeasure,Measure.restrict_univ]
    exact hb
  have hc : Continuous H := by
    apply continuous_induced_rng.mpr
    apply (PiLp.homeomorph 2 (fun _ : DerivIndex n r => DomainLp n 2 ℝ)).symm.continuous.comp
      (f := D)
    apply continuous_pi
    intro i
    exact (VectorValued.coordinateCLM (baseIndex n k)).continuous.comp
      (continuous_subtype_val.comp (derivativePath u i.toList).continuous.fst).fst
  have hc' : Continuous (fun s => (u s).1.val.2) :=
    (continuous_subtype_val.comp u.continuous.fst).snd
  exact ⟨⟨fun s => ⟨_,hg s⟩,(hc.prodMk hc').subtype_mk hg⟩,fun _ => rfl⟩

end
end EAS.Mild
#print axioms EAS.Mild.higher_density_path