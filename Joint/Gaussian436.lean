import Joint436
import EAS.GaussianExamples
import EASD.GaussianState

open MeasureTheory Set EAS.MixedSobolev EAS.GaussianData
open scoped ENNReal
namespace EAS.Mild
variable {d k : ℕ} {σ : ℝ} (hk : ((d+1 : ℕ) : ℝ) < 2 * k)
    (hs : 0 < σ) (hd : σ < (d+1 : ℕ))

include hk hs hd
theorem gaussian_singularity :
    ∃ (lam : ℝ) (c : Fin d → ℝ) (Z : StateSpace (d+1) (k+1)) (L : ℝ),
      0 < lam ∧ (∀ j, 0 < c j) ∧ Function.Injective c ∧
      Submodule.span ℝ (range (velocity lam c)) = ⊤ ∧
      InitialFields Z density (velocity lam c) ∧
      0 < L ∧ L ≤ 1 ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
      lifeRho σ Z 0 = density ∧ lifeVel σ Z 0 = velocity lam c ∧
      (∀ s ∈ Ico (0:ℝ) L, ∀ x, 0 < lifeRho σ Z s x) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤
        eLpNorm (velocity lam c) ∞ volume
      ∧ compressionAt σ density (velocity lam c) = -1
      ∧ {s | Nonempty (InteriorPath σ Z s)} = Ioo 0 L
      ∧ ∀ a < L, ∀ M : ℝ, ∃ s ∈ Ico (0:ℝ) L, a < s ∧
        ENNReal.ofReal M < eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume := by
  obtain ⟨lam,c,hl,hc,hj,hneg,span⟩ := EAS.GaussianExamples.exists_data (d:=d) (σ:=σ) (by simpa using hd)
  obtain ⟨Z,hZ⟩ := gaussian_state k (normalization_pos d).le (diagonal (coefficients lam c))
  have a : InitialFields Z density (velocity lam c) := hZ
  have hn : compressionAt σ density (velocity lam c) = -1 := hneg
  obtain ⟨L,hL,hU,hI,hr,hv,ht,hg,hm⟩ := pointwise_breakdown hk hs hd a density_even
    (velocity_reflection lam c) (outward_sign lam c (fun j => (hc j).le)) (by rw [hn]; norm_num)
  rw [hn] at ht
  refine ⟨lam,c,Z,L,hl,hc,hj,span,a,hL,by simpa using ht,hU,hI,hr,hv,?_,hg,hm,
    hn,interior_domain hk hs hd a.data hU,
    fun _ hj M => maximal_gradient_unbounded hk hs hd a.data hU hj M⟩
  intro s j x
  exact maximal_strict_density hk hs hd (by rw [hr]; exact density_pos) (hI.symm ▸ j) x

include hk hs hd
theorem gaussian_breakdown :
    ∃ (lam : ℝ) (c : Fin d → ℝ) (Z : StateSpace (d+1) (k+1)) (L : ℝ),
      0 < lam ∧ (∀ j, 0 < c j) ∧ Function.Injective c ∧
      Submodule.span ℝ (range (velocity lam c)) = ⊤ ∧
      InitialFields Z density (velocity lam c) ∧
      0 < L ∧ L ≤ 1 ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
      lifeRho σ Z 0 = density ∧ lifeVel σ Z 0 = velocity lam c ∧
      (∀ s ∈ Ico (0:ℝ) L, ∀ x, 0 < lifeRho σ Z s x) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤
        eLpNorm (velocity lam c) ∞ volume := by
  obtain ⟨lam,c,Z,L,hl,hc,hj,span,a,hL,ht,hU,hI,hr,hv,hp,hg,hm,_⟩ :=
    gaussian_singularity (d:=d) hk hs hd
  exact ⟨lam,c,Z,L,hl,hc,hj,span,a,hL,ht,hU,hI,hr,hv,hp,hg,hm⟩

end EAS.Mild
#print axioms EAS.Mild.gaussian_breakdown


#print axioms EAS.Mild.gaussian_singularity
