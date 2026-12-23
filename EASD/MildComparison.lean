import EASD.MildResidual
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace EAS.Mild
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T S a ε B : ℝ} (K : Kernel X ε B) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (he : a + S ≤ T)



theorem Kernel.local_identify {M : ℝ} (hm : 0 ≤ M) {u v : Path X T} (hu : ‖u‖ ≤ M)
    (hv : ‖v‖ ≤ 4*M) (heq : K.Solves hT (K.residual hT u) v)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * (4*M) ≤ 1/4) : v = u := by
  have hh := K.stable hT hs heq (K.solves_residual hT u) hv (hu.trans (by linarith))
  simpa [sub_eq_zero] using hh

omit [CompleteSpace X] in
include K in
theorem Kernel.smaller_time {M : ℝ} (hm : 0 ≤ M) (hle : S ≤ T)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * (4*M) ≤ 1/4) :
    B * (S + 2 * Real.sqrt (S/ε)) * (4*M) ≤ 1/4 := by
  have hb := K.coefficient
  have hp := K.viscosity
  exact le_trans (by gcongr) hs

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {C : ℝ} (L : Kernel Y ε C) (P : X →L[ℝ] Z) (Q : Y →L[ℝ] Z)

theorem local_comparison (hc : Compatible K L P Q) {u : Path X T} {v : Path Y T}
    {M : ℝ} (hm : 0 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hs : B * (T + 2 * Real.sqrt (T/ε)) * (4*M) ≤ 1/4)
    (hs' : C * (T + 2 * Real.sqrt (T/ε)) * (4*M) ≤ 1/4)
    (hr : Related P Q (K.residual hT u) (L.residual hT v)) :
    Related P Q u v := by
  obtain ⟨x,y,hx,hy,hx',hy',hxy⟩ := related_solutions K L P Q hT hc
    (by positivity : 0 ≤ 4*M) (K.residual_bound hT hm hu hs)
    (L.residual_bound hT hm hv hs') hr hs hs'
  rwa [K.local_identify hT hm hu hx hx' hs,L.local_identify hT hm hv hy hy' hs'] at hxy

theorem finite_steps {p : ℝ → Prop} {d : ℝ} (hd : 0 < d) (h0 : p 0)
    (step : ∀ a s : ℝ, 0 ≤ a → 0 ≤ s → s ≤ d → a+s ≤ T →
      (∀ r, 0 ≤ r → r ≤ a → p r) → p (a+s)) :
    ∀ r, 0 ≤ r → r ≤ T → p r := by
  have h (j : ℕ) : ∀ r : ℝ, 0 ≤ r → r ≤ T → r ≤ j*d → p r := by
    induction j with
    | zero =>
      intro r hr _ hb
      simp only [Nat.cast_zero,zero_mul] at hb
      rwa [le_antisymm hb hr]
    | succ j ih =>
      intro r hr ht hb
      by_cases hl : r ≤ j*d
      · exact ih r hr ht hl
      push_cast at hb
      have hh := step (j*d) (r-j*d) (by positivity) (by linarith) (by linarith)
        (by linarith) (fun x hx hy => ih x hx (by linarith) hy)
      rwa [add_sub_cancel] at hh
  intro r hr ht
  obtain ⟨j,hj⟩ := exists_nat_gt (r/d)
  exact h j r hr ht ((div_lt_iff₀ hd).mp hj).le

end
end EAS.Mild
#print axioms EAS.Mild.Kernel.local_identify
#print axioms EAS.Mild.Kernel.smaller_time
#print axioms EAS.Mild.local_comparison
#print axioms EAS.Mild.finite_steps