import EAS.BoundedFlowStability

namespace EAS.BoundedFlowHomeomorph

open Set
open scoped NNReal Topology

/-- An onto characteristic flow is bi-Lipschitz in the initial particle.
In particular it is a genuine homeomorphism at every time. -/
theorem homeomorph {d : ℕ} {T : ℝ} {K : ℝ≥0}
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (X : ℝ → OriginSpace d → OriginSpace d)
    (hX0 : ∀ a, X 0 a = a)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (hXd : ∀ a s, s ∈ Icc 0 T → HasDerivWithinAt (fun r => X r a)
      (u s (X s a)) (Icc 0 T) s)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ e : OriginSpace d ≃ₜ OriginSpace d,
      (∀ a, e a = X t a) ∧
      LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t))) e ∧
      LipschitzWith (Real.toNNReal (Real.exp ((K : ℝ) * t))) e.symm := by
  classical
  let L := Real.toNNReal (Real.exp ((K : ℝ) * t))
  have hL : (L : ℝ) = Real.exp ((K : ℝ) * t) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hf (a b : OriginSpace d) :
      dist (X t a) (X t b) ≤ (L : ℝ) * dist a b := by
    have h := EAS.BoundedFlowStability.distance_forward u hu (fun s => X s a)
      (fun s => X s b) (hXc a) (hXc b) (hXd a) (hXd b) ht
    simpa only [hX0, hL, mul_comm] using h
  have hb (a b : OriginSpace d) :
      dist a b ≤ (L : ℝ) * dist (X t a) (X t b) := by
    have h := EAS.BoundedFlowStability.distance_backward u hu (fun s => X s a)
      (fun s => X s b) (hXc a) (hXc b) (hXd a) (hXd b) ht
    simpa only [hX0, hL, mul_comm] using h
  have hinj : Function.Injective (X t) := by
    intro a b hab
    apply dist_le_zero.mp
    simpa only [hab, dist_self, mul_zero] using hb a b
  let e := Equiv.ofBijective (X t) ⟨hinj, honto t ht⟩
  have hforward : LipschitzWith L e := LipschitzWith.of_dist_le_mul hf
  have hback : LipschitzWith L e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := hb (e.symm a) (e.symm b)
    change dist (e.symm a) (e.symm b) ≤ (L : ℝ) * dist (e (e.symm a)) (e (e.symm b)) at h
    simpa only [Equiv.apply_symm_apply] using h
  let H : OriginSpace d ≃ₜ OriginSpace d :=
    { toEquiv := e
      continuous_toFun := hforward.continuous
      continuous_invFun := hback.continuous }
  exact ⟨H, fun _ => rfl, hforward, hback⟩

end EAS.BoundedFlowHomeomorph

#print axioms EAS.BoundedFlowHomeomorph.homeomorph
