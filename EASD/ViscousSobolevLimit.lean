import EASD.ViscousWeakGraph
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

theorem LocalExtraction.limit_Hm (hp : NonnegativeData Z) (s : Icc (0:ℝ) b.T) :
    ∃ V : W^{k+1,2}(ℝ^n), ‖V‖ ≤ sizeLimit Z ∧
      baseRepresentative V =ᵐ[volume] fun x => p.rho (x,s) := by
  obtain ⟨r,hr,_,h⟩ := p.global_mass hp
  have ht : Tendsto (fun j => b.mass (p.φ j) s) atTop (𝓝 (r s)) :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hr).tendsto_at s
  have hb (j) : ‖densityHGraphCLM (b.U j s).1‖ ≤ sizeLimit Z := by
    rw [norm_densityHGraph]
    exact (norm_fst_le _).trans ((norm_fst_le _).trans (b.cap j s))
  obtain ⟨V,hV,hv⟩ := density_weak_bound (fun j => densityHGraphCLM (b.U (p.φ j) s).1)
    (fun j => hb (p.φ j)) _ _ ht (fun _ => mass_base _)
  exact ⟨V,hV,hv.symm.trans (h s).1⟩

theorem LocalExtraction.limit_velocity_space (s : Icc (0:ℝ) b.T) :
    ∃ V : VField n (k+1), ‖V‖ ≤ sizeLimit Z ∧
      ⇑V.val.1 =ᵐ[volume] fun x => p.velocity (x,s) := by
  let g := fun x => p.velocity (x,s)
  have hc : Continuous g := (p.regular_velocity s).continuous
  have hb (j) : ‖(b.U j s).2‖ ≤ sizeLimit Z := (norm_snd_le _).trans (b.cap j s)
  have hg (x) : ‖g x‖ ≤ sizeLimit Z := by
    apply le_of_tendsto' (p.vel_point s x).norm
    intro j
    exact (continuous_class_bound _ (eval_spatial (b.rep (p.φ j)).smoothV s).continuous
      ((b.rep (p.φ j)).repV s) x).trans ((norm_fst_le _).trans (hb _))
  have hm : MemLp g ∞ volume := memLp_top_of_bound hc.aestronglyMeasurable _
    (Eventually.of_forall hg)
  let v := hm.toLp g
  have hv := sup_rep_bound v hm.coeFn_toLp (sizeLimit_nonneg Z) hg
  have hh (K : Set (Pt n)) (hK : IsCompact K) : TendstoUniformlyOn
      (fun j x => b.vel (p.φ j) (x,s)) g atTop K :=
    ((p.vel_conv K hK).comp (fun x => (x,s))).mono fun _ hx => ⟨hx,mem_univ _⟩
  obtain ⟨V,hV,he⟩ := velocity_weak_bound (fun j => (b.U (p.φ j) s).2)
    (fun j => hb _) v hv (local_test_pair _ _ (fun j =>
      (eval_spatial (b.rep (p.φ j)).smoothV s).continuous) hc
      (fun j => (b.rep (p.φ j)).repV s) hm.coeFn_toLp hh)
  exact ⟨V,hV,he.symm ▸ (show ⇑v =ᵐ[volume] g from hm.coeFn_toLp)⟩

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.limit_Hm
#print axioms EAS.Mild.LocalExtraction.limit_velocity_space

