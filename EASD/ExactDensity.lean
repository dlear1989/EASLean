import EASD.ExactDensityRows
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

theorem density_exact :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {σ ε T : ℝ}, 0 ≤ ε → ∀ p : Slab n k σ ε T, Higher hk p →
      ∀ t ∈ Icc 0 T, ‖p.S t‖ ≤ ‖p.S 0‖ +
        ∫ s in (0:ℝ)..t, P * densityNormRate hk (p.U s) (p.S s) := by
  have hm := orderBound hk
  obtain ⟨CW,hCW,hw⟩ := regularized_density_commutator_estimate hk
  obtain ⟨CQ,hCQ,hq⟩ := density_divergence_graph_bound (Nat.succ_pos k) hm
  let L : ℝ := Fintype.card (JetIndex n (k+1))
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let P := 1 + (CW + L*CQ)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨P,hP,fun {σ ε T} hε p q t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hr (s : ℝ) : 0 ≤ densityNormRate hk (p.U s) (p.S s) :=
    add_nonneg (mul_nonneg (weakJacobianSize_nonneg _ _) (Real.sqrt_nonneg _))
      (mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (norm_nonneg _)) (Real.sqrt_nonneg _))
  apply integrate_norm ht.1 (p.cs.norm.mono hsub) (fun _ => norm_nonneg _)
    ((continuousOn_const.mul (densityNormRate_continuousOn hk p.cu p.cs)).mono hsub)
    (fun s _ => mul_nonneg hP (hr s))
  intro s hs
  have h : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
  obtain ⟨W,hcomm,hW⟩ := hw (p.U s) (q.R s)
  have hx := density_rows _ q.R _ _ W s ε hε (q.dt s h) (q.density s h) hcomm
  have he : (fun a => ‖p.S a‖^2) =ᶠ[𝓝 s] (fun a =>
      ‖lowerOrderCLM (by omega : k+1 ≤ (k+1)+2) (q.R a)‖^2) := by
    filter_upwards [Icc_mem_nhds h.1 h.2] with a ha
    rw [q.trace a ha]
  refine ⟨hx.1.congr_of_eventuallyEq he,?_⟩
  rw [he.deriv_eq]
  apply hx.2.trans
  dsimp only
  rw [q.trace s (Ioo_subset_Icc_self h)] at hW ⊢
  let U := p.U s
  let S := p.S s
  let J := weakJacobianSize hm U
  let G := densityGradientSize hk S
  let B := ‖densityBoundedClass hm S‖
  let E := topWordEnergy U
  let D := densityNormRate hk U S
  have hJ : 0 ≤ J := weakJacobianSize_nonneg _ _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hD : 0 ≤ D := hr s
  have hJE : J*‖S‖ + (G+B)*E ≤ D :=
    add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (norm_sq_le_densityJetEnergy S)) hJ) _
  have hg : J*‖S‖ + G*E ≤ D := by nlinarith only [hJE,hB,hE]
  have hb : J*‖S‖ + B*E ≤ D := by nlinarith only [hJE,hG,hE]
  have hj : J*‖S‖ ≤ D := by nlinarith only [hg,hG,hE]
  have hw' := hW.trans (mul_le_mul_of_nonneg_left hg hCW)
  have hq' := (hq S U (q.Q s) (q.product s h)).trans (mul_le_mul_of_nonneg_left hb hCQ)
  have hsrc : (∑ a, ‖W a‖) + L*‖q.Q s‖ ≤ (CW + L*CQ)*D :=
    (add_le_add hw' (mul_le_mul_of_nonneg_left hq' hL)).trans_eq (by ring)
  apply (add_le_add (mul_le_mul_of_nonneg_right (densityVelocityCoefficients_div_bound hm U)
    (sq_nonneg ‖S‖)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsrc (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg S))).trans
  change J*‖S‖^2 + 2*((CW+L*CQ)*D)*‖S‖ ≤ 2*(P*D)*‖S‖
  unfold P
  nlinarith only [mul_le_mul_of_nonneg_right hj (norm_nonneg S),mul_nonneg hD (norm_nonneg S)]

end
end EAS.UniformTime
#print axioms EAS.UniformTime.density_exact