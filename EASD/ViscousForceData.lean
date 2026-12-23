import EASD.ViscousForceTolerance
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

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

theorem LocalExtraction.mass_error (hp : NonnegativeData Z) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s, (∫ y, |b.sliceR (p.φ j) s y - p.rho (y,s)|) < ε := by
  obtain ⟨r,hr,_,h⟩ := p.global_mass hp
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hr) ε he] with j hj s
  have ha := density_L1_representative (b.mass (p.φ j) s - r s)
    (b.sliceR (p.φ j) s - fun y => p.rho (y,s))
    ((Lp.coeFn_sub _ _).trans ((b.mass_rep (p.φ j) s).sub (h s).1))
  have hb : dist (r s) (b.mass (p.φ j) s) < ε := hj s
  rw [dist_comm,dist_eq_norm,← ha.2] at hb
  exact hb

theorem LocalExtraction.density_cap :
    ∃ M : ℝ, (∀ j s y, |b.sliceR j s y| ≤ M) ∧ (∀ s y, |p.rho (y,s)| ≤ M) := by
  obtain ⟨M,hM⟩ := (b.density_jet [] (by simp)).2
  have ha (j s y) : |b.sliceR j s y| ≤ M := hM j (y,s)
  exact ⟨M,ha,fun s y => le_of_tendsto' (p.rho_point s y).abs (fun j => ha _ _ _)⟩

theorem TimedFamily.mass_cap (j : ℕ) (s : Icc (0:ℝ) b.T) :
    (∫ y, |b.sliceR j s y|) ≤ sizeLimit Z :=
  (density_L1_representative _ _ (b.mass_rep j s)).2.le.trans
    ((mass_norm _).trans ((norm_fst_le _).trans (b.cap j s)))

theorem TimedFamily.radius (hp : NonnegativeData Z) (he : 0 < ε)
    {K : Set (Pt n)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ K, ‖x‖+1 ≤ 2*R) ∧ ∀ j s, tailMass R (b.sliceR j s) < ε := by
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨l,hl,hh⟩ := ((b.tight hp he).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r))).exists
  exact ⟨(l:ℝ)+1,by positivity,fun x hx => by
    change r ≤ (l:ℝ) at hh
    linarith [hr x hx,Nat.cast_nonneg (α:=ℝ) l],hl⟩

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.mass_error
#print axioms EAS.Mild.LocalExtraction.density_cap
#print axioms EAS.Mild.TimedFamily.mass_cap
#print axioms EAS.Mild.TimedFamily.radius

