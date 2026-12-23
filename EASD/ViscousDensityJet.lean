import EASD.ViscousJointVelocity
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
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

theorem functional_control {H E X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (A : H →L[ℝ] E) (hi : Function.Injective A) (L : H →L[ℝ] ℝ)
    (u : ℕ → X → H) {M : ℝ} (hb : ∀ j x, ‖u j x‖ ≤ M)
    (hu : Equicontinuous (fun j x => A (u j x))) :
    Equicontinuous (fun j x => L (u j x)) ∧ ∃ C : ℝ, ∀ j x, ‖L (u j x)‖ ≤ C := by
  refine ⟨?_,‖L‖*M,fun j x => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb j x) L.opNorm_nonneg)⟩
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro e he
  obtain ⟨d,hd,h⟩ := weak_modulus A hi L (M+M) he
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (hu x) d hd] with y hy j
  rw [dist_eq_norm,← map_sub]
  exact h _ ((norm_sub_le _ _).trans (add_le_add (hb j x) (hb j y)))
    (by rw [map_sub,← dist_eq_norm]; exact hy j)

def TimedFamily.rJet (a : List (Fin n)) (j : ℕ) (z : Slab n b.T) :=
  iteratedPartialDeriv a (fun x => (b.rep j).R x z.2) z.1

theorem TimedFamily.density_jet (a : List (Fin n)) (ha : a.length ≤ 1) :
    Equicontinuous (b.rJet a) ∧ ∃ C : ℝ, ∀ j z, ‖b.rJet a j z‖ ≤ C := by
  obtain ⟨L,hL⟩ := sobolev_jet hk (m := k+1) a (by omega)
  let f := fun j z => fullR n k (translateAt (b.U j) z)
  have he : b.rJet a = fun j z => L (f j z) := by
    funext j z
    let g := fun x => (b.rep j).R x z.2
    have hc : ContDiff ℝ (⊤ : ℕ∞) g := eval_spatial (b.rep j).smoothR z.2
    have hr : baseRepresentative (f j z) =ᵐ[volume] translate z.1 g :=
      (shifted_density_ae (b.U j z.2) z.1).trans
        (translate_ae z.1 ((mass_base _).symm.trans ((b.rep j).repR z.2)))
    have hh := hL _ (fun y => g (y+z.1)) (hc.comp (contDiff_id.add contDiff_const)) hr
    simp only [partial_translate,zero_add] at hh
    exact hh.symm
  let H := uniform_flux_control hk (sizeLimit Z) (sizeLimit_nonneg Z)
  have hb (j z) : ‖f j z‖ ≤ H.choose := (H.choose_spec.2 _ (b.shift_cap j z)).1
  rw [he]
  exact functional_control (hBase n (k+1)) hBase_injective L f hb b.joint_density

end
end EAS.Mild
#print axioms EAS.Mild.functional_control
#print axioms EAS.Mild.TimedFamily.density_jet

