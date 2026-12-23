import EASD.LifeGradient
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

include hk hs hd
theorem lifeG_integral_cap (hL : IsLUB (lifetimes σ Z) L)
    (hp : NonnegativeData Z) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ} (c : EulerPath σ Z T), ∀ t ∈ Icc (0:ℝ) T,
      accum c.G t ≤ B := by
  refine ⟨∫ z in Ico (0:ℝ) L, ‖lifeG σ Z z‖,integral_nonneg (fun _ => norm_nonneg _),?_⟩
  intro T c t j
  obtain ⟨U,hU,hu⟩ := lifetime_later hk hs hd hp c
  have ht := j.2.trans_lt (hu.trans_le (hL.1 hU))
  have hsub : Ioc (0:ℝ) t ⊆ Ico 0 L := fun r h => ⟨h.1.le,h.2.trans_lt ht⟩
  unfold accum
  rw [intervalIntegral.integral_of_le j.1]
  have he : (∫ z in Ioc (0:ℝ) t, c.G z) = ∫ z in Ioc (0:ℝ) t, ‖lifeG σ Z z‖ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    rw [lifeG_eq hk hs hd c ⟨hz.1.le,hz.2.trans j.2⟩,Real.norm_of_nonneg (c.jet_pos hk z).1]
  rw [he]
  exact setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => hsub h)

theorem finite_integral_density (hL : IsLUB (lifetimes σ Z) L)
    (hp : NonnegativeData Z) (hi : IntegrableOn (lifeG σ Z) (Ico 0 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {T : ℝ} (c : EulerPath σ Z T), ∀ t ∈ Icc (0:ℝ) T,
      ∀ x, |c.rho t x| ≤ M := by
  obtain ⟨B,_,hb⟩ := lifeG_integral_cap hk hs hd hL hp hi
  obtain ⟨U,hU⟩ := lifetimes_nonempty hk hs hd hp
  obtain ⟨b⟩ := hU
  obtain ⟨R,hR,hr⟩ := b.rho_bounds hk
  refine ⟨R*Real.exp ((n:ℝ)*B),by positivity,?_⟩
  intro T c t j x
  have h0 := ((c.same_at b _ _).mp (c.initial.trans b.initial.symm)).1
  change c.rho 0 = b.rho 0 at h0
  have ha (y) : c.rho 0 y ≤ R := by
    rw [h0]
    exact (le_abs_self _).trans (hr 0 (left_mem_Icc.mpr b.positive.le) y).1
  rw [abs_of_nonneg (c.positive_data hk hs hd hp t j x)]
  exact (c.rho_exp hk hR ha j x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb c t j) (Nat.cast_nonneg _))) hR)

end
end EAS.Mild
#print axioms EAS.Mild.lifeG_integral_cap
#print axioms EAS.Mild.finite_integral_density

