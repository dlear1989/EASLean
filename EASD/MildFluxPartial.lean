import EASD.MildFluxGaussian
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
theorem mass_partial (hz : ContDiff ℝ (⊤ : ℕ∞) (shiftState Z))
    {b : Pt n → ℝ} (hb : Continuous b) (he : ⇑(massClass Z.1) =ᵐ[volume] b) (i : Fin n) :
    ⇑(massClass (iteratedPartialDeriv [i] (shiftState Z) 0).1) =ᵐ[volume]
      PDE.partialDeriv i b := by
  obtain ⟨L,hL⟩ := density_point hk
  have h : b = L ∘ shiftState Z :=
    Measure.eq_of_ae_eq (he.symm.trans (hL _)) hb (L.continuous.comp hz.continuous)
  have hh := @map_partials n (StateSpace n k) ℝ _ (stateNormed n k) _ _ L _ hz [i]
  change _ =ᵐ[volume] iteratedPartialDeriv [i] b
  rw [h,hh]
  apply (hL _).trans
  exact Eventually.of_forall fun x => congrArg L (partial_state hz [i] x)

omit [NeZero n] in
theorem heat_mass_rep (ht : 0 < t) (X : StateSpace n k) :
    ⇑(massClass (freeOp n k t X).1) =ᵐ[volume] gaussianFlow t (massClass X.1) := by
  rw [freeOp_apply]
  simp only [freeDensity,dite_eq_left ht]
  exact densityHeat_base ht X.1

theorem flux_partial (ht : 0 < t) (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (s : Icc (0:ℝ) T) (i : Fin n) :
    ⇑(massClass (freeOp n k t (derivativePath (stateProduct (stateFlux hk i) u u) [i] s)).1)
      =ᵐ[volume] fun x => PDE.partialDeriv i (gaussianFlow t
        (fun y => massClass (u s).1 y • (u s).2.val.1 y)) x i := by
  have hf := flux_orbit hk i hu
  let F := gaussianFlow t (fun y => massClass (u s).1 y • (u s).2.val.1 y)
  let P := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
  have hc : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_gaussianFlow ht le_rfl (flux_mem_one hk (u s).1 (u s).2)
  have he : ⇑(massClass (freeOp n k t (stateProduct (stateFlux hk i) u u s)).1)
      =ᵐ[volume] P ∘ F := by
    have hh := heat_flux_component hk ht i (u s).1 (u s).2
    exact (heat_mass_rep ht (stateProduct (stateFlux hk i) u u s)).trans
      (Eventually.of_forall fun x => congrFun hh x)
  have h := mass_partial hk (freeOp_orbit hk (smooth_at_time hf s) t)
    (P.continuous.comp hc.continuous) he i
  have hd := freeOp_path_partial hk hf s [i] t
  refine EventuallyEq.trans (Eventually.of_forall fun x => congrArg (fun V : StateSpace n k => massClass V.1 x) hd) ?_
  have hp := map_partials P hc [i]
  exact h.trans (Eventually.of_forall fun x => congrFun hp x)

end
end EAS.Mild
#print axioms EAS.Mild.heat_mass_rep
#print axioms EAS.Mild.mass_partial
#print axioms EAS.Mild.flux_partial

