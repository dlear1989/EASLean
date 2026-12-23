import EASD.ViscousWeakVelocity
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

open SobolevSpace.VectorValued
theorem velocity_weak_bound (U : ℕ → VelocitySpace n m (Pt n)) {M : ℝ} (hb : ∀ j, ‖U j‖ ≤ M)
    (v : HeatLp n ∞ (Pt n)) (hv : ‖v‖ ≤ M)
    (h : ∀ φ : Test n, Tendsto (fun j => testPairing ∞ φ (U j).val.1)
      atTop (𝓝 (testPairing ∞ φ v))) :
    ∃ V : VelocitySpace n m (Pt n), ‖V‖ ≤ M ∧ V.val.1 = v := by
  have ha (a : Fin m → Fin n) (j : ℕ) : ‖(U j).val.2 a‖ ≤ M :=
    (norm_le_pi_norm _ a).trans ((norm_snd_le _).trans (hb j))
  choose W hW l hl hh hw using fun a => weak_bounded_limit (fun j => (U j).val.2 a) (ha a)
  have hc : (v,W) ∈ graph n m (Pt n) := by
    apply (mem_graph _).mpr
    intro a φ
    let ψ := iteratedPartialDerivTest (List.ofFn a) φ
    have hzero (j) : testPairing ∞ ψ (U j).val.1 -
        (-1:ℝ)^m • testPairing 2 φ ((U j).val.2 a) = 0 :=
      (mem_graph _).mp (U j).property a φ
    have : (l a).NeBot := hl a
    apply PiLp.ext
    intro i
    let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
    have ht := ((L.continuous.tendsto _).comp (h ψ)).mono_left (hh a)
    have hu := hw a (L.comp (testPairing 2 φ))
    have hg : Tendsto (fun j => L (testPairing ∞ ψ (U j).val.1 -
        (-1:ℝ)^m • testPairing 2 φ ((U j).val.2 a))) (l a)
        (𝓝 (L (testPairing ∞ ψ v - (-1:ℝ)^m • testPairing 2 φ (W a)))) := by
      simp only [map_sub,map_smul]
      exact ht.sub (hu.const_smul _)
    have he := tendsto_nhds_unique hg (show Tendsto _ (l a) (𝓝 (0:ℝ)) from by
      simp only [hzero,map_zero]; exact tendsto_const_nhds)
    exact he
  exact ⟨⟨(v,W),hc⟩,max_le hv ((pi_norm_le_iff_of_nonneg ((norm_nonneg v).trans hv)).mpr hW),rfl⟩

end
end EAS.Mild
#print axioms EAS.Mild.velocity_weak_bound

