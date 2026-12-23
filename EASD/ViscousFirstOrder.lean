import EASD.ViscousFatou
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

theorem LocalExtraction.row_limit (s : Icc (0:ℝ) b.T) (a : List (Fin n)) (ha : a.length ≤ 1) :
    ∀ x, Tendsto (fun j => iteratedPartialDeriv a (b.sliceR (p.φ j) s) x)
      atTop (𝓝 (iteratedPartialDeriv a (fun y => p.rho (y,s)) x)) :=
  fun x => ((p.joint_rho a ha).conv _ (isCompact_singleton (x:=(x,s)))).tendsto_at
    (mem_singleton (x,s))

theorem LocalExtraction.limit_W11 (s : Icc (0:ℝ) b.T) :
    ∃ V : W^{1,1}(ℝ^n; ℝ), ‖V‖ ≤ (1+n:ℝ)*sizeLimit Z ∧
      ⇑(V.val (baseIndex n 1)) =ᵐ[volume] fun x => p.rho (x,s) := by
  let D := fun j => (b.U (p.φ j) s).1
  let f := fun j => b.sliceR (p.φ j) s
  let g := fun x => p.rho (x,s)
  have hg : ContDiff ℝ 1 g := p.density_limit.regular s
  have hb (j) (i : DerivIndex n 1) : ‖(D j).val.2.val i‖ ≤ sizeLimit Z :=
    (PiLp.norm_apply_le _ i).trans ((norm_snd_le (D j).val).trans ((norm_fst_le (b.U (p.φ j) s)).trans (b.cap (p.φ j) s)))
  have hr (j) : ⇑(massClass (D j)) =ᵐ[volume] f j := b.mass_rep _ _
  have hx := fatou_row (fun j => (D j).val.2.val (baseIndex n 1)) f g
    (fun j => (massClass_ae _).symm.trans (hr j)) hg.continuous
    (p.row_limit s [] (by simp)) (fun j => hb j _)
  have hy (i : Fin n) := fatou_row (fun j => (D j).val.2.val (singleDerivIndex n i))
    (fun j => PDE.partialDeriv i (f j)) (PDE.partialDeriv i g)
    (fun j => row_partial _ ((eval_spatial (b.rep (p.φ j)).smoothR s).of_le (by simp)) (hr j) i)
    (hg.continuous_partialDeriv i) (p.row_limit s [i] (by simp)) (fun j => hb j _)
  obtain ⟨V,hV,_⟩ := VectorValued.existsUnique_firstOrder_of_contDiffOn_memLp
    (Ω:=⊤) hg.contDiffOn hx.1 (fun i => (hy i).1)
  refine ⟨V,?_,?_⟩
  · have hh := PiLp.norm_le_sum_norm V.val
    rw [sum_derivIndex_one] at hh
    apply hh.trans
    rw [add_mul,one_mul]
    apply add_le_add (hx.2 _ hV.1)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hy i).2 _ (hV.2 i))
  have he := hV.1
  simp only [domainMeasure,TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  exact he

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.row_limit
#print axioms EAS.Mild.LocalExtraction.limit_W11

