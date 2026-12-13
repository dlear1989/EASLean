import EAS.GaussianGeometry
import EAS.GaussianRegularity
import EAS.GaussianBlowup

namespace EAS.GaussianExamples

open MeasureTheory Set
open scoped NNReal Topology

/-- The Gamma threshold is finite and strictly positive throughout the
full locally integrable range; lambda can therefore be chosen above it. -/
theorem threshold_pos {d : ℕ} {σ : ℝ} (hdim : σ < (d : ℝ)+1) :
    0 < EAS.GaussianBlowup.threshold d σ := by
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ)+1-σ)/2)
  · exact Real.Gamma_pos_of_pos (by positivity)

/-- Nonvacuous, genuinely multidimensional Gaussian initial data for each
allowed exponent. The initial compression can be normalized to -1, and
the transverse coefficients are positive and pairwise distinct. This is
existence of data, not the PDE local-existence theorem of block D. -/
theorem exists_data {d : ℕ} {σ : ℝ} (hdim : σ < (d : ℝ)+1) :
    ∃ (lam : ℝ) (c : Fin d → ℝ),
      0 < lam ∧ (∀ j, 0 < c j) ∧ Function.Injective c ∧
      (fderiv ℝ (EAS.GaussianData.velocity lam c) 0 (EuclideanSpace.single (0 : Fin (d+1)) 1)) 0 +
        EAS.originConvolution σ (EAS.GaussianData.density (d := d)) = -1 ∧
      Submodule.span ℝ (range (EAS.GaussianData.velocity lam c)) = ⊤ := by
  let lam := EAS.GaussianBlowup.threshold d σ + 1
  let c : Fin d → ℝ := fun j => (j.val : ℝ) + 1
  have hlam : 0 < lam := by dsimp only [lam]; linarith [threshold_pos hdim]
  have hc (j : Fin d) : 0 < c j := by dsimp only [c]; positivity
  have hinj : Function.Injective c := by
    intro j k h
    apply Fin.ext
    dsimp only [c] at h
    exact_mod_cast (add_right_cancel h)
  refine ⟨lam, c, hlam, hc, hinj, ?_, EAS.GaussianGeometry.span_range_velocity hlam c hc⟩
  rw [EAS.GaussianData.longitudinal_derivative, EAS.GaussianData.convolution_eq_gamma hdim]
  dsimp only [lam, EAS.GaussianBlowup.threshold]
  ring

/-- Distinct positive transverse coefficients break covariance under an
actual isometric quarter turn, exactly as in the final example paragraph. -/
theorem transverse_not_covariant {d : ℕ} (lam : ℝ) (c : Fin d → ℝ)
    (hc : Function.Injective c) (j k : Fin d) (hjk : j ≠ k) :
    EAS.GaussianData.velocity lam c
        (EAS.GaussianGeometry.quarterTurn j.succ k.succ (EuclideanSpace.single j.succ 1)) ≠
      EAS.GaussianGeometry.quarterTurn j.succ k.succ
        (EAS.GaussianData.velocity lam c (EuclideanSpace.single j.succ 1)) := by
  apply EAS.GaussianGeometry.not_covariant lam c j.succ k.succ (by intro h; exact hjk (Fin.succ_injective d h))
  simp only [EAS.GaussianData.coefficients, Fin.cases_succ]
  exact fun h => hjk (hc h)

end EAS.GaussianExamples

#print axioms EAS.GaussianExamples.exists_data
#print axioms EAS.GaussianExamples.transverse_not_covariant
