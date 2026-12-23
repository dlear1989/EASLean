import EASD.ViscousLocalLimit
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

open scoped Laplacian InnerProductSpace
open EAS.Viscous
theorem cutoff_drift {ε M N : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) (hN : 0 ≤ N) (he : ε ≤ 1)
    {ρ : ℝ → Pt n → ℝ} {u : ℝ → Pt n → Pt n}
    (hc : ContinuousOn ρ.uncurry (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × Pt n =>
      densityScalarEvolution ε (ρ p.1) (u p.1) (PDE.divergence (u p.1)) p.2)
      (Ioo 0 T ×ˢ univ))
    (hi : ∀ t ∈ Icc 0 T, Integrable (ρ t))
    (hn : ∀ t ∈ Ioo 0 T, (∫ x, ρ t x) ≤ N)
    (hp : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ ρ t x)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ M)
    (hf : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (ρ t))
    (hu : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (u t))
    (htime : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => ρ s x)
      (densityScalarEvolution ε (ρ t) (u t) (PDE.divergence (u t)) x) t) :
    ∀ a ∈ Icc 0 T, ∀ R : ℝ, 0 < R →
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    (∀ x : Pt n, ‖fderiv ℝ (radialCutoff R) x‖ ≤ A) →
    (∀ x : Pt n, |PDE.laplacian (radialCutoff R) x| ≤ B) →
    |(∫ x, radialCutoff R x * ρ a x) - ∫ x, radialCutoff R x * ρ 0 x| ≤
      (A*M+B)*N*T := by
  intro a ha R hR A B hA hB hgrad hlap
  have ht := ha.1.trans ha.2
  rcases ha.1.eq_or_lt with heq|ha0
  · rw [heq,sub_self,abs_zero]
    positivity
  let ζ := radialCutoff (n := n) R
  let E := fun s => ∫ x, ζ x * ρ s x
  let D := fun s => densityScalarEvolution ε (ρ s) (u s) (PDE.divergence (u s))
  have hs : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right ha.2
  have hs' : Ioo 0 a ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ha.2
  have hbound : |(E a - E 0) / (a - 0)| ≤ (A*M + ε*B)*N := by
    have hz : ContDiff ℝ 2 ζ := (radialCutoff_contDiff _).of_le (by simp)
    have hcz : HasCompactSupport ζ := radialCutoff_hasCompactSupport hR
    have he : ContinuousOn E (Icc 0 a) := by
      apply continuousOn_integral_of_compact_support (f := fun t x => ζ x * ρ t x) hcz
      · exact (hz.continuous.comp continuous_snd).continuousOn.mul
          (hc.mono (show Icc 0 a ×ˢ (univ : Set (Pt n)) ⊆ _ from fun _ h => ⟨hs h.1,h.2⟩))
      · intro t x _ hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hd (t : ℝ) (ht : t ∈ Ioo 0 a) :
        HasDerivAt E (∫ x, ζ x * D t x) t :=
      density_cutoff_hasDerivAt_integral (f := ρ) (D := D) isOpen_Ioo hz.continuous hcz
        (hc.mono (show Ioo 0 T ×ˢ (univ : Set (Pt n)) ⊆ _ from
          fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩)) hD htime (hs' ht)
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope E
      (fun t => ∫ x, ζ x * D t x) ha0 he hd
    rw [← ht']
    have htT := hs' ht
    have hl (x : Pt n) : |Δ ζ x| ≤ B := by
      rw [← hz.contDiffAt.coordinate_laplacian_eq_laplacian]
      exact hlap x
    exact (mass_test_abs hz (hf t htT) (hu t htT) hcz (hi t (Ioo_subset_Icc_self htT))
      (hp t htT) hA hε hgrad hl (hv t htT)).trans
        (mul_le_mul_of_nonneg_left (hn t htT) (by positivity))
  rw [sub_zero,abs_div,abs_of_pos ha0] at hbound
  exact ((div_le_iff₀ ha0).mp hbound).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_of_le_one_left hB he)) hN) ha.2 ha0.le (by positivity))

end
end EAS.Mild
#print axioms EAS.Mild.cutoff_drift

