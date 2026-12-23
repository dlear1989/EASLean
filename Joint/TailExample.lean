/- Adapted from the Open Math OS audit of 5f2c2fe, bridges/BridgeTailExample.lean. -/
import TailThreshold
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace EAS.TailExample

open EAS.HomogeneousInterpolation

theorem exists_smooth_compact_support_nonzero_momentum (n : ℕ) [NeZero n] :
    ∃ (ρ : Point n → ℝ) (u : Point n → Point n),
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
      HasCompactSupport ρ ∧ HasCompactSupport u ∧
      (∀ y, 0 ≤ ρ y) ∧ (∫ y, ρ y • u y) ≠ 0 := by
  let φ : ContDiffBump (0 : Point n) := default
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e : Point n := EuclideanSpace.single i 1
  let u : Point n → Point n := (φ : Point n → ℝ) • (fun _ : Point n => e)
  have hφ_diff : ContDiff ℝ ∞ (φ : Point n → ℝ) := φ.contDiff
  have hφ_cont : Continuous (φ : Point n → ℝ) := φ.continuous
  have hφ_comp : HasCompactSupport (φ : Point n → ℝ) := φ.hasCompactSupport
  have hu_diff : ContDiff ℝ ∞ u := by
    simpa [u] using hφ_diff.smul (contDiff_const (c := e))
  have hu_cont : Continuous u := hu_diff.continuous
  have hu_comp : HasCompactSupport u := by
    simpa [u] using hφ_comp.smul_right (f' := fun _ : Point n => e)
  have he_nonzero : e ≠ 0 := by
    intro he
    have hcoord := congrArg (fun v : Point n => v i) he
    simp [e] at hcoord
  have hφ0 : φ (0 : Point n) = 1 := by
    apply φ.one_of_mem_closedBall
    simp [φ.rIn_pos.le]
  have hψ_cont : Continuous (fun y : Point n => φ y * φ y) :=
    hφ_cont.mul hφ_cont
  have hψ_comp : HasCompactSupport (fun y : Point n => φ y * φ y) :=
    hφ_comp.mul_right (f' := fun y : Point n => φ y)
  have hψ_nonneg : 0 ≤ fun y : Point n => φ y * φ y := by
    intro y
    exact mul_self_nonneg _
  have hψ0 : (fun y : Point n => φ y * φ y) (0 : Point n) ≠ 0 := by
    simp [hφ0]
  have hscalar_pos : 0 < ∫ y : Point n, φ y * φ y :=
    hψ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hψ_comp hψ_nonneg hψ0
  have hmom :
      (∫ y : Point n, (φ : Point n → ℝ) y • u y)
        = (∫ y : Point n, φ y * φ y) • e := by
    calc
      ∫ y : Point n, (φ : Point n → ℝ) y • u y
          = ∫ y : Point n, (φ y * φ y) • e := by
              apply integral_congr_ae
              filter_upwards with y
              simp [u, smul_smul]
      _ = (∫ y : Point n, φ y * φ y) • e := by
              exact integral_smul_const _ _
  have hmomentum_ne : (∫ y : Point n, (φ : Point n → ℝ) y • u y) ≠ 0 := by
    rw [hmom]
    exact smul_ne_zero hscalar_pos.ne' he_nonzero
  exact ⟨(φ : Point n → ℝ), u, hφ_diff, hu_diff, hφ_comp, hu_comp,
    (fun y => φ.nonneg), hmomentum_ne⟩

theorem exists_alignment_not_L2 (n : ℕ) [NeZero n] {σ : ℝ}
    (hs : 0 < σ) (hd : 2 * σ ≤ n) :
    ∃ (ρ : Point n → ℝ) (u : Point n → Point n),
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
      HasCompactSupport ρ ∧ HasCompactSupport u ∧
      (∀ y, 0 ≤ ρ y) ∧
      Tendsto (fun x => ‖x‖ ^ σ • physicalAlignment σ ρ u x)
        (Bornology.cobounded (Point n)) (𝓝 (∫ y, ρ y • u y)) ∧
      ¬ MemLp (physicalAlignment σ ρ u) 2 volume := by
  obtain ⟨ρ, u, hρd, hud, hρc, huc, hρnonneg, hmom⟩ :=
    exists_smooth_compact_support_nonzero_momentum n
  refine ⟨ρ, u, hρd, hud, hρc, huc, hρnonneg, ?_, ?_⟩
  · exact alignment_momentum_limit hs hρd.continuous hud.continuous huc
  · exact alignment_not_L2 hs hd hρd.continuous hud.continuous huc hmom

end EAS.TailExample

#print axioms EAS.TailExample.exists_smooth_compact_support_nonzero_momentum
#print axioms EAS.TailExample.exists_alignment_not_L2
