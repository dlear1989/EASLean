import EAS.HalfSpaceDifferentialSign
import EAS.HalfSpaceInfimum

namespace EAS.TruncatedInfimum

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction

noncomputable def value {X : Type*} [TopologicalSpace X] (q : X →ᵇ ℝ) : ℝ :=
  min 0 (sInf (range q))

/-- Truncating at zero removes the need to assume that the spatial infimum
is nonpositive, or attained anywhere. -/
theorem continuousOn {X : Type*} [TopologicalSpace X] [Nonempty X]
    {T : ℝ} (q : ℝ → (X →ᵇ ℝ)) (hq : ContinuousOn q (Icc 0 T)) :
    ContinuousOn (fun s => value (q s)) (Icc 0 T) := by
  have h := EAS.HalfSpaceInfimum.infimum_image_continuousOn univ (Set.univ_nonempty) hq
  simpa only [value, image_univ, Function.comp_def, id_eq] using (continuous_const.min continuous_id).comp_continuousOn h

/-- Duhamel and Gronwall propagate nonnegativity on the whole space with
a truncated spatial infimum. This is independent of reflection symmetry. -/
theorem nonneg {X : Type*} [TopologicalSpace X] [Nonempty X] {T C : ℝ}
    (q : ℝ → (X →ᵇ ℝ)) (flow : ℝ → X → X) (dz b : X → ℝ → ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hq : ContinuousOn q (Icc 0 T))
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (flow t))
    (hinit : ∀ a, 0 ≤ q 0 (flow 0 a))
    (hz : ∀ a, ContinuousOn (fun s => q s (flow s a)) (Icc 0 T))
    (hbc : ∀ a, ContinuousOn (b a) (Icc 0 T))
    (hb : ∀ a s, s ∈ Icc 0 T → 0 ≤ b a s)
    (hd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => q r (flow r a)) (dz a s) s)
    (hsource : ∀ a s, s ∈ Ioo 0 T → C * value (q s) ≤ dz a s + b a s * q s (flow s a)) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ q t x := by
  let m := fun s => value (q s)
  have hmc : ContinuousOn m (Icc 0 T) := continuousOn q hq
  have hmn (s : ℝ) : m s ≤ 0 := min_le_left _ _
  let B (a : X) (s : ℝ) := ∫ r in (0 : ℝ)..s, b a r
  have hBc (a : X) : ContinuousOn (B a) (Icc 0 T) :=
    EAS.TrajectoryWeight.damping_primitive_continuousOn hT (hbc a)
  have hBm (a : X) : MonotoneOn (B a) (Icc 0 T) :=
    EAS.TrajectoryWeight.damping_primitive_mono (hbc a) (hb a)
  have hCm : ContinuousOn (fun s => C * m s) (Icc 0 T) := continuousOn_const.mul hmc
  have hlower (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ s in (0 : ℝ)..t, C * m s) ≤ m t := by
    have hi : IntervalIntegrable (fun s => C * m s) volume 0 t := (hCm.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
    have hpoint (x : X) : (∫ s in (0 : ℝ)..t, C * m s) ≤ q t x := by
      obtain ⟨a, rfl⟩ := honto t ht x
      have hwc : ContinuousOn (fun s => Real.exp (B a s - B a t) * (C * m s)) (Icc 0 T) :=
        (Real.continuous_exp.comp_continuousOn ((hBc a).sub continuousOn_const)).mul hCm
      have hw : IntervalIntegrable (fun s => Real.exp (B a s - B a t) * (C * m s)) volume 0 t := (hwc.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1
      have hrem := EAS.HalfSpaceSignPropagation.remove_damping_lower ht.1 hC
        (fun s _ => hmn s)
        (fun s hs => (EAS.TrajectoryWeight.weight_bounds
          (hBm a ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)).2) hi hw
      have htraj := EAS.TrajectoryDuhamel.trajectory_duhamel_lower ht (hz a) (hbc a) hCm (hd a) (hsource a)
      rw [EAS.TrajectoryWeight.normalized_duhamel] at htraj
      have hp : 0 ≤ q 0 (flow 0 a) / Real.exp (B a t) := div_nonneg (hinit a) (Real.exp_pos _).le
      linarith
    apply le_min
    · rw [intervalIntegral.integral_of_le ht.1]
      apply integral_nonpos_of_ae
      exact Filter.Eventually.of_forall (fun s => mul_nonpos_of_nonneg_of_nonpos hC (hmn s))
    · exact le_csInf (Set.range_nonempty (q t)) (fun y hy => by obtain ⟨x, rfl⟩ := hy; exact hpoint x)
  intro t ht x
  have hmpos := EAS.HalfSpaceSignPropagation.envelope_nonneg hC hmc hlower ht
  have hbounded : BddBelow (range (q t)) := by
    simpa only [image_univ] using ((q t).isBounded_image univ).bddBelow
  exact hmpos.trans ((min_le_right _ _).trans (csInf_le hbounded ⟨x, rfl⟩))

end EAS.TruncatedInfimum

#print axioms EAS.TruncatedInfimum.nonneg
