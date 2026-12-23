import EASD.ViscousForceData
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

def slabForce (σ : ℝ) (ρ : Slab n T → ℝ) (v : Slab n T → Pt n) (z : Slab n T) :=
  physicalAlignment σ (fun y => ρ (y,z.2)) (fun y => v (y,z.2)) z.1

theorem LocalExtraction.force_limit (hp : NonnegativeData Z)
    (K : Set (Pt n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun j => slabForce σ (b.rho (p.φ j)) (b.vel (p.φ j)))
      (slabForce σ p.rho p.velocity) atTop (K ×ˢ univ) := by
  obtain ⟨M,hM,hG⟩ := p.density_cap
  obtain ⟨_,_,_,hm⟩ := p.global_mass hp
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  obtain ⟨d,hD,h⟩ := force_tolerance hs hd (norm_nonneg Z.2.val.1) M (sizeLimit Z) he
  obtain ⟨R,hR,hr,ht⟩ := b.radius hp hD hK
  have hc := isCompact_closedBall (0 : Pt n) (2*R)
  filter_upwards [p.mass_error hp hD,Metric.tendstoUniformlyOn_iff.mp (p.rho_conv _ hc) d hD,
    Metric.tendstoUniformlyOn_iff.mp (p.vel_conv _ hc) d hD] with j hj hρ hv z hz
  rw [dist_comm,dist_eq_norm]
  have hmem (y : Pt n) (hy : ‖y‖ ≤ 2*R) :
      (y,z.2) ∈ Metric.closedBall (0 : Pt n) (2*R) ×ˢ univ :=
    ⟨mem_closedBall_zero_iff.mpr hy,mem_univ _⟩
  refine h z.1 hR (hr z.1 hz.1) (b.speed_bound hp (p.φ j) z.2)
    (p.speed_bound hp z.2) (eval_spatial (b.rep (p.φ j)).smoothV z.2).continuous
    (p.cont_velocity.comp (continuous_id.prodMk continuous_const))
    (b.positive_mass hp (p.φ j) z.2).2.2.1 (hm z.2).2.2.2.1
    (hM _ _) (hG _) (b.mass_cap _ _) (hj _).le (ht _ _).le ?_ ?_
  · intro y hy
    have hh := hρ _ (hmem y hy)
    rw [dist_comm,Real.dist_eq] at hh
    exact hh.le
  intro y hy
  have hh := hv _ (hmem y hy)
  rw [dist_comm,dist_eq_norm] at hh
  exact hh.le

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.force_limit

