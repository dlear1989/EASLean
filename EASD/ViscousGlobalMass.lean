import EASD.ViscousMassCauchy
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

omit [NeZero n] in
theorem identify_mass {u : ℕ → Mass n} {v : Mass n} (h : Tendsto u atTop (𝓝 v))
    {f : ℕ → Pt n → ℝ} {g : Pt n → ℝ} (hf : ∀ j, ⇑(u j) =ᵐ[volume] f j)
    (hg : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    ⇑v =ᵐ[volume] g := by
  obtain ⟨ψ,hψ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hp,ae_all_iff.mpr hf] with x hx he
  exact tendsto_nhds_unique hx (((hg x).comp hψ.tendsto_atTop).congr'
    (Eventually.of_forall fun j => (he (ψ j)).symm))

theorem LocalExtraction.rho_point (s : Icc (0:ℝ) b.T) (x : Pt n) :
    Tendsto (fun j => b.sliceR (p.φ j) s x) atTop (𝓝 (p.rho (x,s))) :=
  (p.rho_conv _ (isCompact_singleton (x:=x))).tendsto_at
    (show (x,s) ∈ ({x} : Set (Pt n)) ×ˢ univ from ⟨mem_singleton _,mem_univ _⟩)

theorem LocalExtraction.global_mass (hp : NonnegativeData Z) :
    ∃ r : Path (Mass n) b.T, Tendsto (b.massPath ∘ p.φ) atTop (𝓝 r) ∧
      r b.zeroTime = massClass Z.1 ∧ ∀ s,
      (⇑(r s) =ᵐ[volume] fun x => p.rho (x,s)) ∧ (∀ x, 0 ≤ p.rho (x,s)) ∧
      ‖r s‖ = ‖massClass Z.1‖ ∧ Integrable (fun x => p.rho (x,s)) ∧
      (∫ x, p.rho (x,s)) = ‖massClass Z.1‖ := by
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete (p.mass_cauchy hp)
  have ht (s) : Tendsto (fun j => b.mass (p.φ j) s) atTop (𝓝 (r s)) :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hr).tendsto_at s
  have h0 := b.mass_initial.comp p.mono.tendsto_atTop
  refine ⟨r,hr,tendsto_nhds_unique (ht _) h0,?_⟩
  intro s
  have he := identify_mass (ht s) (fun j => b.mass_rep (p.φ j) s) (p.rho_point s)
  have hn (x) : 0 ≤ p.rho (x,s) := ge_of_tendsto' (p.rho_point s x)
    (fun j => (b.positive_mass hp (p.φ j) s).1 x)
  have hm := tendsto_nhds_unique (ht s).norm (h0.norm.congr'
    (Eventually.of_forall fun j => (b.positive_mass hp (p.φ j) s).2.1.symm))
  have hi := density_L1_representative _ _ he
  exact ⟨he,hn,hm,hi.1,(integral_congr_ae (Eventually.of_forall fun x =>
    (abs_of_nonneg (hn x)).symm)).trans (hi.2.trans hm)⟩

end
end EAS.Mild
#print axioms EAS.Mild.identify_mass
#print axioms EAS.Mild.LocalExtraction.rho_point
#print axioms EAS.Mild.LocalExtraction.global_mass

