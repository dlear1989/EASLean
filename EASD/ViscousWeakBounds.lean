import EASD.ViscousInviscid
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

open PDE.Analysis.WeakCompactness

theorem weak_bounded_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) {M : ℝ} (hb : ∀ j, ‖u j‖ ≤ M) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun j => L (u j)) l (𝓝 (L v)) := by
  have hc : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hb j
  obtain ⟨v,l,hl,hw⟩ := exists_ultrafilter_tendsto_weak_of_isBounded_range_filter atTop u hc
  exact ⟨v,norm_le_of_tendsto_of_norm_le hw (Eventually.of_forall hb),
    l,inferInstance,hl,fun L => tendsto_evaluation hw L⟩

theorem density_weak_bound (U : ℕ → W^{m,2}(ℝ^n)) {M : ℝ} (hb : ∀ j, ‖U j‖ ≤ M)
    (r : ℕ → Mass n) (v : Mass n) (hr : Tendsto r atTop (𝓝 v))
    (he : ∀ j, ⇑(r j) =ᵐ[volume] baseRepresentative (U j)) :
    ∃ V : W^{m,2}(ℝ^n), ‖V‖ ≤ M ∧ ⇑v =ᵐ[volume] baseRepresentative V := by
  obtain ⟨V,hV,l,hl,h,hw⟩ := weak_bounded_limit U hb
  refine ⟨V,hV,?_⟩
  have ht (φ : Test n) : testPairing 1 φ v = testPairing 2 φ (hBase n m V) := by
    have hu := ((testPairing 1 φ).continuous.tendsto v).comp hr
    apply tendsto_nhds_unique (hu.mono_left h)
    apply (hw ((testPairing 2 φ).comp (hBase n m))).congr'
    refine Eventually.of_forall fun j => ?_
    change testPairing 2 φ (hBase n m (U j)) = testPairing 1 φ (r j)
    rw [testPairing_apply,testPairing_apply]
    have ha : ⇑(hBase n m (U j)) =ᵐ[volume] ⇑(r j) :=
      (toVolume_ae _).trans (he j).symm
    exact integral_congr_ae (ha.mono fun _ hx => congrArg (_ • ·) hx)
  have heq : ⇑v =ᵐ[volume] ⇑(hBase n m V) := by
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp v).locallyIntegrable le_rfl)
      ((Lp.memLp _).locallyIntegrable (by norm_num))
    intro φ hφ hc
    let ψ : Test n := TestFunction.mk φ hφ hc (Set.subset_univ _)
    have hh := ht ψ
    rw [testPairing_apply,testPairing_apply] at hh
    exact hh
  exact heq.trans (toVolume_ae _)

end
end EAS.Mild
#print axioms EAS.Mild.weak_bounded_limit
#print axioms EAS.Mild.density_weak_bound

