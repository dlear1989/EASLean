import EAS.ClassicalBlowup
import EASD.ArticlePointwise
import EASD.InteriorDomain
import EASD.ArticleGradient

namespace EAS.Mild

/-- The actual EASLean compact theorem discharges the adapter's input. -/
theorem compact_from_easlean : CompactBound := by
  intro d T σ hT sol hr hs hd hp he hv ho hn
  let f := sol.fields
  let a : EAS.ClassicalInterval.Fields d T :=
    ⟨f.density, f.densityDeriv, f.velocity, f.velocityDeriv, f.velocitySecond,
      f.density_continuous, f.densityDeriv_continuous, f.velocity_continuous,
      f.velocityDeriv_continuous, f.velocitySecond_continuous,
      f.density_integrable, f.density_L1_continuous, f.density_hasFDerivAt,
      f.velocity_hasFDerivAt, f.velocityDeriv_hasFDerivAt⟩
  let b : EAS.ClassicalInterval.Solution d T hT σ :=
    ⟨a,sol.density_equation,sol.velocity_equation⟩
  have hb : EAS.ClassicalDensityW11.Regular b.fields := ⟨hr.integrable,hr.continuous_L1⟩
  exact EAS.ClassicalBlowup.time_bound b hb hs hd hp he hv ho hn

end EAS.Mild
#print axioms EAS.Mild.compact_from_easlean

open MeasureTheory Set EAS.MixedSobolev
open scoped ENNReal
namespace EAS.Mild
variable {d k : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))

variable {r : EAS.DMirror.OriginSpace d → ℝ}
    {v : EAS.DMirror.OriginSpace d → EAS.DMirror.OriginSpace d}
include hk hs hd
theorem pointwise_breakdown (a : InitialFields Z r v)
    (he : ∀ j x, r (EAS.DMirror.reflectCoord j x) = r x)
    (hv : ∀ j x, v (EAS.DMirror.reflectCoord j x) = EAS.DMirror.reflectCoord j (v x))
    (ho : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (v x) j.succ)
    (hn : compressionAt σ r v < 0) :
    ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
      lifeRho σ Z 0 = r ∧ lifeVel σ Z 0 = v ∧
      L ≤ 1 / (-compressionAt σ r v) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤ eLpNorm v ∞ volume :=
  pointwise_of_compact hk hs hd compact_from_easlean a he hv ho hn

/-- Breakdown with the exact set of positive existence times, in the class
with equations only in the open interval. -/
theorem pointwise_singularity (a : InitialFields Z r v)
    (he : ∀ j x, r (EAS.DMirror.reflectCoord j x) = r x)
    (hv : ∀ j x, v (EAS.DMirror.reflectCoord j x) = EAS.DMirror.reflectCoord j (v x))
    (ho : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (v x) j.succ)
    (hn : compressionAt σ r v < 0) :
    ∃ L : ℝ, 0 < L ∧ {s | Nonempty (InteriorPath σ Z s)} = Ioo 0 L ∧
      live σ Z = Ico 0 L ∧ lifeRho σ Z 0 = r ∧ lifeVel σ Z 0 = v ∧
      L ≤ 1 / (-compressionAt σ r v) ∧
      (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ ∧
      (⨆ s ∈ Ico (0:ℝ) L, eLpNorm (lifeVel σ Z s) ∞ volume) ≤ eLpNorm v ∞ volume ∧
      ∀ a < L, ∀ M : ℝ, ∃ s ∈ Ico (0:ℝ) L, a < s ∧
        ENNReal.ofReal M < eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume := by
  obtain ⟨L,hl,hL,hi,hr,hu,ht,hg,hm⟩ := pointwise_breakdown hk hs hd a he hv ho hn
  exact ⟨L,hl,interior_domain hk hs hd a.data hL,hi,hr,hu,ht,hg,hm,
    fun _ hj M => maximal_gradient_unbounded hk hs hd a.data hL hj M⟩

end EAS.Mild
#print axioms EAS.Mild.pointwise_breakdown
#print axioms EAS.Mild.pointwise_singularity


namespace EAS.Mild
open EAS.UniformTime
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {n k : ℕ} [NeZero n] {σ : ℝ}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

include hk hs hd
/-- Uniform local existence, uniqueness on overlaps and continuation,
all in the same class with the equations on the interior. -/
theorem interior_local_to_maximal :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      Nonempty (InteriorPath σ Z (1/(2*C*initialSize Z))) ∧
      (∀ T S : ℝ, ∀ b : InteriorPath σ Z T, ∀ c : InteriorPath σ Z S,
        ∀ t : ℝ, ∀ j : t ∈ Icc (0:ℝ) T, ∀ i : t ∈ Icc (0:ℝ) S,
          b.W ⟨t,j⟩ = c.W ⟨t,i⟩ ∧ b.rho t = c.rho t ∧ b.vel t = c.vel t) ∧
      ContinuousOn (lifeState σ Z) (live σ Z) ∧ lifeState σ Z 0 = Z ∧
      ((live σ Z = Ici 0 ∧ {s | Nonempty (InteriorPath σ Z s)} = Ioi 0) ∨
        ∃ L : ℝ, 0 < L ∧ live σ Z = Ico 0 L ∧
          {s | Nonempty (InteriorPath σ Z s)} = Ioo 0 L ∧
          (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤) := by
  obtain ⟨C,hC,h⟩ := local_to_maximal hk hs hd
  refine ⟨C,hC,fun Z hp => ?_⟩
  obtain ⟨⟨a⟩,_,hc,hz,alt⟩ := h Z hp
  refine ⟨⟨a.asPath.toInterior⟩,fun _ _ b c _ j i => b.unique hk hs hd c j i,hc,hz,?_⟩
  rcases alt with h | ⟨L,hl,hL,hi,hg⟩
  · exact Or.inl ⟨h,interior_global_domain hk hs hd h hp⟩
  · exact Or.inr ⟨L,hl,hi,interior_domain hk hs hd hp hL,hg⟩

end EAS.Mild
#print axioms EAS.Mild.interior_local_to_maximal
