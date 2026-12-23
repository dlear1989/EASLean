import EASD.MildHigherDensity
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
theorem higher_velocity_row (α : List (Fin n)) (ha : k+1 ≤ α.length) :
    ∃ f : Path (HeatLp n 2 (Pt n)) T, ∀ s,
      ⇑(f s) =ᵐ[volume] iteratedPartialDeriv α (fun x => q.V x s) := by
  let β := α.take (k+1)
  let γ := α.drop (k+1)
  have he : α = β ++ γ := (List.take_append_drop _ _).symm
  have hl : β.length = k+1 := by simp [β,ha]
  have hw (l : List (Fin n)) (j : ℕ) (h : l.length = j) :
      ∃ i : Fin j → Fin n, List.ofFn i = l := by
    subst j
    exact ⟨l.get,List.ofFn_get l⟩
  obtain ⟨i,hi⟩ := hw _ _ hl
  have hc : Continuous (fun s => (derivativePath u γ s).2.val.2 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (derivativePath u γ).continuous.snd).snd
  refine ⟨⟨_,hc⟩,fun s => ?_⟩
  rw [he,← hi]
  exact velocity_L2_row hk hu q s γ i

include hk hu q in
theorem higher_velocity_path (r : ℕ) (hr : k ≤ r) :
    ∃ V : Path (VField n r) T, ∀ s, (V s).val.1 = (u s).2.val.1 := by
  choose D hD using fun i : Fin (r+1) → Fin n =>
    higher_velocity_row hk hu q (List.ofFn i) (by simp; omega)
  let W := fun s => ((u s).2.val.1,fun i => D i s)
  have hw (s : Icc (0:ℝ) T) : W s ∈ graph n (r+1) (Pt n) := by
    apply (mem_graph_iff_weak _).mpr
    intro i
    apply (VectorValued.hasWeakDerivativeOn_iteratedPartialDeriv (eval_spatial q.smoothV s)
      (List.ofFn i)).congr_ae
    · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
      exact (q.repV s).symm
    · simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
      exact (hD i s).symm
  have hc : Continuous W := (continuous_subtype_val.comp u.continuous.snd).fst.prodMk
    (continuous_pi fun i => (D i).continuous)
  exact ⟨⟨_,hc.subtype_mk hw⟩,fun _ => rfl⟩

omit [NeZero n] in
theorem combine_high {r : ℕ} (R : Path (DensitySpace n r) T) (V : Path (VField n r) T)
    (hR : ∀ s, (R s).val.2 = (u s).1.val.2) (hV : ∀ s, (V s).val.1 = (u s).2.val.1) :
    ∃ v : Path (StateSpace n r) T, ∀ s, observe n k (u s) = observe n r (v s) := by
  refine ⟨⟨fun s => (R s,V s),R.continuous.prodMk V.continuous⟩,fun s => ?_⟩
  have hh : massClass (u s).1 = massClass (R s) := by
    unfold massClass
    rw [hR]
  exact Prod.ext hh (hV s).symm

include hk hu q in
theorem higher_state_path (r : ℕ) (hr : k ≤ r) :
    ∃ v : Path (StateSpace n r) T, ∀ s, observe n k (u s) = observe n r (v s) := by
  exact (higher_density_path hk hu q r).elim fun R hR =>
    (higher_velocity_path hk hu q r hr).elim fun V hV =>
      combine_high (u := u) R V hR hV

end
end EAS.Mild
#print axioms EAS.Mild.higher_velocity_row
#print axioms EAS.Mild.higher_velocity_path
#print axioms EAS.Mild.combine_high
#print axioms EAS.Mild.higher_state_path