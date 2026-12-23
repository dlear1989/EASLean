import EASD.ExactVelocityRows
import EASD.ExactDensity
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

theorem velocity_exact {σ : ℝ} (hs : 0 < σ) (hd : σ < n) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {ε T : ℝ}, 0 ≤ ε → ∀ p : Slab n k σ ε T, Higher hk p →
      ∀ t ∈ Icc 0 T, top (p.U t) ≤ top (p.U 0) +
        ∫ s in (0:ℝ)..t, Q * manuscriptVelocityRate (orderBound hk) (p.U s) (p.S s) (p.r s) := by
  have hm := orderBound hk
  have hm0 := Nat.succ_pos k
  obtain ⟨K,hK,hf⟩ := physical_velocity_force hm0 hm hs hd
  obtain ⟨C,hC,hc⟩ := velocity_source_sum hm0 hm
  let Q := max (C+1) (velocityForceFactor n (k+1) * K)
  have hQ : 0 ≤ Q := le_max_of_le_left (by positivity)
  refine ⟨Q,hQ,fun {ε T} hε p q t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  apply integrate_norm ht.1 ((top_continuous.comp_continuousOn p.cu).mono hsub)
    (fun s => Real.sqrt_nonneg _)
    ((continuousOn_const.mul (manuscriptVelocityRate_continuous hm p.cu p.cs p.cr)).mono hsub)
  · intro s _
    have hj := weakJacobianSize_nonneg hm (p.U s)
    have htop : 0 ≤ topWordEnergy (p.U s) := Real.sqrt_nonneg _
    apply mul_nonneg hQ
    unfold manuscriptVelocityRate
    positivity
  intro s hst
  have h : s ∈ Ioo 0 T := ⟨hst.1,hst.2.trans_le ht.2⟩
  have hr := p.repS s (Ioo_subset_Icc_self h)
  obtain ⟨F,hp,hF⟩ := hf p.U (p.S s) s ε (density_L1_representative _ _ hr).1 (q.velocity s h)
  obtain ⟨W,hw⟩ := q.high s h
  have rows := velocity_rows_from_pde hm0 hm p.U F s ε hp
    (velocityRow_regular p.U (q.du s h) W hw)
  obtain ⟨hdt,hineq⟩ := velocity_rows hm0 hm p.U F s ε hε rows
  refine ⟨hdt,hineq.trans ?_⟩
  let U := p.U s
  let J := weakJacobianSize hm U
  let A := alignmentRate hm U (p.S s)
  let L := velocityForceFactor n (k+1)
  have hL : 0 ≤ L := by unfold L velocityForceFactor; positivity
  have hj : 0 ≤ J := weakJacobianSize_nonneg hm U
  have hn : 0 ≤ top U := Real.sqrt_nonneg _
  have hx : J * top U ≤ J * topWordEnergy U :=
    mul_le_mul_of_nonneg_left (top_comparison U).1 hj
  have hf' := (hc U F).trans (add_le_add_left (mul_le_mul_of_nonneg_left hF hL) _)
  have he := physicalVelocityRate_le hm U (p.S s) (p.r s) hr (C+1) K
  change _ ≤ 2*(Q*manuscriptVelocityRate hm U (p.S s) (p.r s))*top U
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) hn)
  apply (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 2)) hn) _).trans
  change J*top U^2 + 2*(L*(K*A)+C*J*topWordEnergy U)*top U ≤
    2*((C+1)*J*topWordEnergy U+L*(K*A))*top U
  nlinarith only [mul_le_mul_of_nonneg_right hx hn,mul_nonneg hj (sq_nonneg (top U))]

end
end EAS.UniformTime
#print axioms EAS.UniformTime.velocity_exact