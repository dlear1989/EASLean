import EASD.PicardRelated
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {ε B C T R : ℝ} (K : Kernel X ε B) (L : Kernel Y ε C)
    (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z) (hT : 0 ≤ T)

theorem related_solutions (hc : Compatible K L P Q) (hr : 0 ≤ R)
    {f : Path X T} {g : Path Y T} (hf : ‖f‖ ≤ R/2) (hg : ‖g‖ ≤ R/2)
    (he : Related P Q f g)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4)
    (hs' : C * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4) :
    ∃ (u : Path X T) (v : Path Y T), ‖u‖ ≤ R ∧ ‖v‖ ≤ R ∧
      K.Solves hT f u ∧ L.Solves hT g v ∧ Related P Q u v := by
  obtain ⟨u,hu,heu,hU⟩ := picard_tendsto K hT hr f hf hs
  obtain ⟨v,hv,hev,hV⟩ := picard_tendsto L hT hr g hg hs'
  refine ⟨u,v,hu,hv,heu,hev,?_⟩
  have hh (j : ℕ) : Related P Q ((K.step hT f)^[j] 0) ((L.step hT g)^[j] 0) := by
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact step_related K L P Q hT hc he ih
  intro t
  have h1 := (P.continuous.tendsto _).comp ((continuous_eval_const t).tendsto u |>.comp hU)
  have h2 := (Q.continuous.tendsto _).comp ((continuous_eval_const t).tendsto v |>.comp hV)
  exact tendsto_nhds_unique (h1.congr (fun j => hh j t)) h2

omit [CompleteSpace X] [CompleteSpace Y] in
include K L in
theorem paired_time {M : ℝ} (hm : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ B * (T + 2 * Real.sqrt (T/ε)) * (2*M) ≤ 1/4 ∧
      C * (T + 2 * Real.sqrt (T/ε)) * (2*M) ≤ 1/4 := by
  obtain ⟨t,ht,hs⟩ := EAS.HeatTimeFactor.exists_contraction_time
    (C := 8*(B+C)*M) K.viscosity
  have hb := K.coefficient
  have hc := L.coefficient
  have h : (B+C) * (t + 2 * Real.sqrt (t/ε)) * (2*M) ≤ 1/4 := by
    nlinarith only [hs,mul_nonneg (mul_nonneg (add_nonneg hb hc) hm) ht.le]
  refine ⟨t,ht,?_,?_⟩
  · apply le_trans _ h
    gcongr; exact le_add_of_nonneg_right hc
  · apply le_trans _ h
    gcongr; exact le_add_of_nonneg_left hb

end
end EAS.Mild
#print axioms EAS.Mild.related_solutions
#print axioms EAS.Mild.paired_time