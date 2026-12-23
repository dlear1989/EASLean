import EASD.MildDensitySource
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

omit [NeZero n] in
theorem path_mass_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] HeatLp n 1 ℝ) (f : Fin n → Path X T) (s : Icc (0:ℝ) T)
    (b : Fin n → Pt n → ℝ) (hb : ∀ i, ⇑(M (f i s)) =ᵐ[volume] b i) :
    ⇑(M ((-(∑ i, f i)) s)) =ᵐ[volume] fun x => -(∑ i, b i x) := by
  have hh (S : Finset (Fin n)) :
      ⇑(∑ i ∈ S, M (f i s)) =ᵐ[volume] fun x => ∑ i ∈ S, b i x := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 1 volume
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans ((hb i).add ih)
  rw [ContinuousMap.neg_apply,ContinuousMap.sum_apply,map_neg,map_sum]
  exact (Lp.coeFn_neg _).trans (hh Finset.univ).neg

theorem densitySource_ae (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) :
    ⇑(massClass (densitySource hk u s).1) =ᵐ[volume] fun x =>
      -(∑ i : Fin n, PDE.partialDeriv i (fun y => q.R y s * q.V y s i) x) := by
  obtain ⟨L,hL⟩ := density_point hk
  refine @path_mass_sum n T (StateSpace n k) _ (stateNormed n k)
    ((ContinuousLinearMap.fst ℝ _ _).comp (observe n k))
    (fun i => derivativePath (stateProduct (stateFlux hk i) u u) [i]) s
    (fun i => PDE.partialDeriv i (fun y => q.R y s * q.V y s i)) ?_
  intro i
  have hc : Continuous (fun y => q.R y s * q.V y s i) :=
    (eval_spatial q.smoothR s).continuous.mul
      ((EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).continuous.comp (eval_spatial q.smoothV s).continuous)
  have he : ⇑(massClass (fluxComponent hk i (u s).1 (u s).2)) =ᵐ[volume]
      fun y => q.R y s * q.V y s i := by
    refine (fluxComponent_ae hk i _ _).trans ?_
    filter_upwards [q.repR s,q.repV s] with y hr hv
    rw [hr,hv]
  exact derivative_observed L (fun Z => massClass Z.1) hL (flux_orbit hk i hu) s hc he [i]

end
end EAS.Mild
#print axioms EAS.Mild.path_mass_sum
#print axioms EAS.Mild.densitySource_ae