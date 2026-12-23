import EASD.ViscousGlobalMass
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

def LocalExtraction.velocity (z : Slab n b.T) : Pt n :=
  WithLp.toLp 2 (fun i => p.vel i z)

theorem LocalExtraction.cont_velocity : Continuous p.velocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_pi fun i => p.cont (.inr (⟨[],by simp⟩,i)))

theorem vector_uniform {X : Type*} {K : Set X} (f : ℕ → X → Pt n) (g : X → Pt n)
    (h : ∀ i, TendstoUniformlyOn (fun j x => f j x i) (fun x => g x i) atTop K) :
    TendstoUniformlyOn f g atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e he
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hh := eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i)
    (e/n) (by positivity)
  filter_upwards [hh] with j hj x hx
  rw [dist_eq_norm]
  apply (PiLp.norm_le_sum_norm _).trans_lt
  calc
    _ < ∑ _i : Fin n, e/n := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact (dist_eq_norm (g x i) (f j x i)).symm.trans_lt (hj i x hx)
    _ = e := by simp [mul_div_cancel₀ _ hn.ne']

theorem LocalExtraction.vel_conv (K : Set (Pt n)) (hK : IsCompact K) :
    TendstoUniformlyOn (b.vel ∘ p.φ) p.velocity atTop (K ×ˢ univ) :=
  vector_uniform _ _ (fun i => (p.velocity_limit i).conv [] (by simp) K hK)

theorem LocalExtraction.vel_point (s : Icc (0:ℝ) b.T) (x : Pt n) :
    Tendsto (fun j => b.vel (p.φ j) (x,s)) atTop (𝓝 (p.velocity (x,s))) :=
  (p.vel_conv _ (isCompact_singleton (x:=x))).tendsto_at
    (show (x,s) ∈ ({x} : Set (Pt n)) ×ˢ univ from ⟨mem_singleton _,mem_univ _⟩)

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.cont_velocity
#print axioms EAS.Mild.vector_uniform
#print axioms EAS.Mild.LocalExtraction.vel_conv
#print axioms EAS.Mild.LocalExtraction.vel_point

