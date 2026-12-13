import EAS.FlowSeparation
import EAS.FlowOntoHalfSpace
import EAS.OriginIntegral
import EAS.Continuation

namespace EAS.CoordinateFlowGeometry

open Set
open scoped NNReal

/-- A Lipschitz velocity component vanishing on the symmetry plane is
bounded by the distance to that plane, on both sides. -/
theorem velocity_coordinate_bound {d : ℕ} (j : Fin (d + 1))
    (u : OriginSpace d → OriginSpace d) {K : ℝ≥0} (hu : LipschitzWith K u)
    (hz : ∀ x, x j = 0 → (u x) j = 0) (x : OriginSpace d) :
    |(u x) j| ≤ (K : ℝ) * |x j| := by
  let e : OriginSpace d := EuclideanSpace.single j 1
  let y := x - x j • e
  have hy : y j = 0 := by simp [y, e, PiLp.sub_apply]
  have huv := hz y hy
  have hxy : x - y = x j • e := by dsimp only [y]; module
  calc
    _ = ‖(u x - u y) j‖ := by simp only [PiLp.sub_apply, huv, sub_zero, Real.norm_eq_abs]
    _ ≤ ‖u x - u y‖ := PiLp.norm_apply_le _ _
    _ ≤ (K : ℝ) * dist x y := by simpa only [dist_eq_norm] using hu.dist_le_mul x y
    _ = _ := by rw [dist_eq_norm, hxy, norm_smul]; simp [e, Real.norm_eq_abs]

/-- A trajectory starting on the plane stays on it; this is derived
from the same distance estimate as halfspace preservation. -/
theorem coordinate_stays_zero {T : ℝ} {K : ℝ≥0} {x v : ℝ → ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (h0 : x 0 = 0)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt x (v s) s)
    (hb : ∀ s ∈ Ioo 0 T, |v s| ≤ (K : ℝ) * |x s|)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t = 0 := by
  have hq (s : ℝ) (hs : s ∈ Ioo 0 T) := (hd s hs).mul (hd s hs)
  have hderiv (s : ℝ) (hs : s ∈ Ioo 0 T) :
      v s * x s + x s * v s ≤ (2 * (K : ℝ)) * (x s * x s) := by
    have hp := mul_le_mul_of_nonneg_right (hb s hs) (abs_nonneg (x s))
    have heq : (K : ℝ) * |x s| * |x s| = (K : ℝ) * (x s * x s) := by
      rw [mul_assoc, ← sq, sq_abs, sq]
    rw [← abs_mul, heq] at hp
    have hl := (le_abs_self (v s * x s)).trans hp
    nlinarith
  have h := EAS.continuation_differential (a := fun _ => 2 * (K : ℝ))
    continuousOn_const (hc.mul hc)
    (fun s hs => (hq s hs).differentiableAt)
    (fun s hs => by rw [(hq s hs).deriv]; exact hderiv s hs) ht
  simp only [Pi.mul_apply, h0, zero_mul] at h
  have heq : x t * x t = 0 := le_antisymm h (mul_self_nonneg _)
  exact (mul_self_eq_zero.mp heq)

/-- Global surjectivity plus the actual coordinate ODE and plane bound
imply surjectivity onto the positive halfspace. No reflection covariance
of the flow or separate positive-side hypothesis is assumed. -/
theorem positive_halfspace_onto {d : ℕ} {T : ℝ} {K : ℝ≥0}
    (j : Fin (d + 1)) (X : ℝ → OriginSpace d → OriginSpace d)
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hXc : ∀ a, ContinuousOn (fun s => X s a) (Icc 0 T))
    (hXd : ∀ a s, s ∈ Ioo 0 T → HasDerivAt (fun r => X r a) (u s (X s a)) s)
    (hX0 : ∀ a, X 0 a = a)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (hz : ∀ s ∈ Icc 0 T, ∀ x, x j = 0 → (u s x) j = 0)
    (honto : ∀ t ∈ Icc 0 T, Function.Surjective (X t)) :
    ∀ t ∈ Icc 0 T, ∀ y, 0 < y j → ∃ a, 0 < a j ∧ X t a = y := by
  have hc (a : OriginSpace d) : ContinuousOn (fun s => (X s a) j) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hXc a)
  have hd (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      HasDerivAt (fun r => (X r a) j) (u s (X s a) j) s := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s (hXd a s hs)
  have hb (a : OriginSpace d) (s : ℝ) (hs : s ∈ Ioo 0 T) :
      |u s (X s a) j| ≤ (K : ℝ) * |(X s a) j| :=
    velocity_coordinate_bound j (u s) (hu s ⟨hs.1.le, hs.2.le⟩) (hz s ⟨hs.1.le, hs.2.le⟩) _
  intro t ht y hy
  obtain ⟨a, ha⟩ := honto t ht y
  refine ⟨a, ?_, ha⟩
  by_contra! h
  rcases lt_or_eq_of_le h with hn | hz0
  · have hpos : 0 < -(X 0 a) j := by rw [hX0]; linarith
    have hneg := EAS.flow_positive_halfspace (L := (K : ℝ)) (hc a).neg hpos
      (fun s hs => (hd a s hs).neg)
      (fun s hs => by simpa only [Pi.neg_apply, abs_neg] using hb a s hs) ht
    simp only [Pi.neg_apply] at hneg
    rw [ha] at hneg
    linarith
  · have hzero : (X 0 a) j = 0 := by rw [hX0]; exact hz0
    have hzT := coordinate_stays_zero (hc a) hzero (hd a) (hb a) ht
    rw [ha] at hzT
    linarith

end EAS.CoordinateFlowGeometry

#print axioms EAS.CoordinateFlowGeometry.positive_halfspace_onto
