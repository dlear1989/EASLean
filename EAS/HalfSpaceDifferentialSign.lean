import EAS.TrajectoryDuhamel
import EAS.TrajectoryWeight
import EAS.HalfSpaceSignPropagation
import EAS.HalfSpace

namespace EAS.HalfSpaceDifferentialSign

open Set MeasureTheory

/-- Assemble Duhamel, the concrete damping weight, and Grönwall.
The source lower bound is assumed as a differential inequality; the flow,
continuity of the spatial infimum, and its nonpositivity remain explicit. -/
theorem sign_of_differential_estimate
    {H : Type*} [Nonempty H] {T C : ℝ}
    (v : ℝ → H → ℝ) (X : ℝ → H → H)
    (dz b : H → ℝ → ℝ) (m : ℝ → ℝ)
    (hC : 0 ≤ C)
    (hm : ∀ t ∈ Icc 0 T, m t = sInf (Set.range (v t)))
    (hb : ∀ t ∈ Icc 0 T, BddBelow (Set.range (v t)))
    (hc : ContinuousOn m (Icc 0 T))
    (hm0 : ∀ t ∈ Icc 0 T, m t ≤ 0)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hinit : ∀ a, 0 ≤ v 0 (X 0 a))
    (hz : ∀ a, ContinuousOn (fun s => v s (X s a)) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (b a) (Icc 0 T))
    (hbpos : ∀ a s, s ∈ Icc 0 T → 0 ≤ b a s)
    (hd : ∀ a s, s ∈ Ioo 0 T →
      HasDerivAt (fun r => v r (X r a)) (dz a s) s)
    (hsource : ∀ a s, s ∈ Ioo 0 T →
      C * m s ≤ dz a s + b a s * v s (X s a)) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v t x := by
  by_cases hT : 0 ≤ T
  · let B : H → ℝ → ℝ := fun a t => ∫ s in (0 : ℝ)..t, b a s
    have hBc (a : H) : ContinuousOn (B a) (Icc 0 T) :=
      EAS.TrajectoryWeight.damping_primitive_continuousOn hT (hbc a)
    have hBm (a : H) : MonotoneOn (B a) (Icc 0 T) :=
      EAS.TrajectoryWeight.damping_primitive_mono (hbc a) (hbpos a)
    have hCm : ContinuousOn (fun s => C * m s) (Icc 0 T) :=
      continuousOn_const.mul hc
    apply EAS.HalfSpaceSignPropagation.sign_of_trajectory_estimate
      v X (fun a t => v 0 (X 0 a) / Real.exp (B a t))
      (fun a t s => Real.exp (B a s - B a t)) m
      hC hm hb hc hm0 honto
    · intro a t _
      exact div_nonneg (hinit a) (Real.exp_pos _).le
    · intro a t ht s hs
      exact (EAS.TrajectoryWeight.weight_bounds
        (hBm a ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)).2
    · intro t ht
      exact (hCm.mono (fun s hs =>
        ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
    · intro a t ht
      have hw : ContinuousOn (fun s =>
          Real.exp (B a s - B a t) * (C * m s)) (Icc 0 T) :=
        (Real.continuous_exp.comp_continuousOn
          ((hBc a).sub continuousOn_const)).mul hCm
      exact (hw.mono (fun s hs =>
        ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
    · intro a t ht
      have h := EAS.TrajectoryDuhamel.trajectory_duhamel_lower
        ht (hz a) (hbc a) hCm (hd a) (hsource a)
      rw [EAS.TrajectoryWeight.normalized_duhamel] at h
      exact h
  · intro t ht
    exact (hT (ht.1.trans ht.2)).elim

/-- Sign propagation for a reflected alignment equation with nonnegative
source weights of uniformly bounded mass. This discharges the source lower
bound from the preceding theorem, but assumes the reflected equation itself. -/
theorem sign_of_reflected_equation
    {H : Type*} [Nonempty H] [MeasurableSpace H] {μ : Measure H} {T C : ℝ}
    (v : ℝ → H → ℝ) (X : ℝ → H → H)
    (dz b : H → ℝ → ℝ) (A : H → ℝ → H → ℝ) (m : ℝ → ℝ)
    (hC : 0 ≤ C)
    (hm : ∀ t ∈ Icc 0 T, m t = sInf (Set.range (v t)))
    (hb : ∀ t ∈ Icc 0 T, BddBelow (Set.range (v t)))
    (hc : ContinuousOn m (Icc 0 T))
    (hm0 : ∀ t ∈ Icc 0 T, m t ≤ 0)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t))
    (hinit : ∀ a, 0 ≤ v 0 (X 0 a))
    (hz : ∀ a, ContinuousOn (fun s => v s (X s a)) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (b a) (Icc 0 T))
    (hbpos : ∀ a s, s ∈ Icc 0 T → 0 ≤ b a s)
    (hd : ∀ a s, s ∈ Ioo 0 T →
      HasDerivAt (fun r => v r (X r a)) (dz a s) s)
    (hA : ∀ a s, s ∈ Ioo 0 T → Integrable (A a s) μ)
    (hAv : ∀ a s, s ∈ Ioo 0 T →
      Integrable (fun y => A a s y * v s y) μ)
    (hApos : ∀ a s, s ∈ Ioo 0 T → ∀ᵐ y ∂μ, 0 ≤ A a s y)
    (hmass : ∀ a s, s ∈ Ioo 0 T → (∫ y, A a s y ∂μ) ≤ C)
    (heq : ∀ a s, s ∈ Ioo 0 T →
      dz a s + b a s * v s (X s a) = ∫ y, A a s y * v s y ∂μ) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ v t x := by
  apply sign_of_differential_estimate v X dz b m
    hC hm hb hc hm0 honto hinit hz hbc hbpos hd
  intro a s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
  rw [heq a s hs]
  apply EAS.halfspace_source_lower (hm0 s hs')
    (hA a s hs) (hAv a s hs) (hApos a s hs) _ (hmass a s hs)
  exact Filter.Eventually.of_forall (fun y => by
    rw [hm s hs']
    exact csInf_le (hb s hs') ⟨y, rfl⟩)

end EAS.HalfSpaceDifferentialSign

#print axioms EAS.HalfSpaceDifferentialSign.sign_of_differential_estimate

#print axioms EAS.HalfSpaceDifferentialSign.sign_of_reflected_equation
