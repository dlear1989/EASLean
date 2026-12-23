import EASD.MollifiedStateLift
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {ε B C T R : ℝ} (K : Kernel X ε B) (L : Kernel Y ε C)
    (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z) (hT : 0 ≤ T)

def Related (u : Path X T) (v : Path Y T) := ∀ t, P (u t) = Q (v t)

def Compatible : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x y, P x = Q y → P (K.op r x x) = Q (L.op r y y)

theorem step_related (hc : Compatible K L P Q) {f u : Path X T} {g v : Path Y T}
    (hf : Related P Q f g) (hu : Related P Q u v) :
    Related P Q (K.step hT f u) (L.step hT g v) := by
  intro t
  simp only [Kernel.step, ContinuousMap.add_apply, map_add, hf t]
  congr 1
  change P (∫ r in Ioc 0 T, K.integrand hT u u t r) =
    Q (∫ r in Ioc 0 T, L.integrand hT v v t r)
  rw [← P.integral_comp_comm (K.integrand_integrable hT u u t),
      ← Q.integral_comp_comm (L.integrand_integrable hT v v t)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  unfold Kernel.integrand
  by_cases h : r ∈ Iic t.val
  · rw [indicator_of_mem h, indicator_of_mem h]
    exact hc r hr.1 _ _ (hu _)
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero, map_zero]

theorem picard_tendsto (hr : 0 ≤ R) (f : Path X T) (hf : ‖f‖ ≤ R/2)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * R ≤ 1/4) :
    ∃ u : Path X T, ‖u‖ ≤ R ∧ K.Solves hT f u ∧
      Tendsto (fun j : ℕ => (K.step hT f)^[j] 0) atTop (𝓝 u) := by
  obtain ⟨u,⟨hu,he⟩,_⟩ := K.fixed_point hT hr f hf hs
  refine ⟨u,hu,(K.solves_iff hT f u).mpr he,?_⟩
  have hb (j : ℕ) : ‖(K.step hT f)^[j] 0‖ ≤ R := by
    induction j with
    | zero => simpa using hr
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact K.step_bound hT hr f hf hs ih
  have hd (j : ℕ) : ‖(K.step hT f)^[j] 0 - u‖ ≤ (1/2 : ℝ)^j * ‖u‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ', mul_assoc]
      have h := K.step_contract hT f hs (hb j) hu
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun j => norm_nonneg _) hd
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ‖u‖

end
end EAS.Mild
#print axioms EAS.Mild.Related
#print axioms EAS.Mild.Compatible
#print axioms EAS.Mild.step_related
#print axioms EAS.Mild.picard_tendsto