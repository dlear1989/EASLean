import EASD.ViscousFluxBound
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

omit [NeZero n] in
theorem two_sums_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X →L[ℝ] Y) (f g : Fin n → Path X T)
    (s : Icc (0:ℝ) T) {C : ℝ} (hf : ∀ i, ‖P (f i s)‖ ≤ C) (hg : ∀ i, ‖P (g i s)‖ ≤ C)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ‖P (-((∑ i, f i) s) + ε • ((∑ i, g i) s))‖ ≤ n * C + n * C := by
  rw [map_add,map_neg,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
  exact add_le_add (sum_path_bound P f s hf)
    ((mul_le_of_le_one_left (norm_nonneg _) he').trans (sum_path_bound P g s hg))

include hk hs hd in
theorem density_rate_bound (M : ℝ) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {u : Path (StateSpace n (k+1)) T},
      ContDiff ℝ (⊤ : ℕ∞) (shiftPath u) → ∀ (s : Icc (0:ℝ) T), ‖u s‖ ≤ M →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ‖lowDensity n k (k-1) (by omega)
        (ratePath (Nat.succ_pos k) (orderBound hk) hs hd μ ε u s)‖ ≤ C := by
  let C := Classical.choose (uniform_flux_control hk M hm)
  have hc : 0 ≤ C := (Classical.choose_spec (uniform_flux_control hk M hm)).1
  refine ⟨n*C+n*C,by positivity,?_⟩
  intro T u hu s hM ε he he'
  have hb := (Classical.choose_spec (uniform_flux_control hk M hm)).2 _ hM
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr : k-1 ≤ k+1 := by omega
  let f := fun i : Fin n => derivativePath (stateProduct (stateFlux (orderBound hk) i) u u) [i]
  let g := fun i : Fin n => derivativePath u [i,i]
  have hf (i) : ‖lowDensity n k (k-1) hr (f i s)‖ ≤ C :=
    (low_word_bound hk hr (flux_orbit (orderBound hk) i hu) s [i] (by simp; omega)).trans (hb.2 i)
  have hg (i) : ‖lowDensity n k (k-1) hr (g i s)‖ ≤ C :=
    (low_word_bound hk hr hu s [i,i] (by simp; omega)).trans hb.1
  exact @two_sums_bound n T ε (StateSpace n (k+1)) (W^{k-1,2}(ℝ^n)) _ (stateNormed n (k+1))
    _ _ (lowDensity n k (k-1) hr) f g s C hf hg he he'

end
end EAS.Mild
#print axioms EAS.Mild.two_sums_bound
#print axioms EAS.Mild.density_rate_bound

