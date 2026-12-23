import EASD.FourierUniform
import PDE.Analysis.Fourier.SobolevMoments
import PDE.Analysis.Fourier.L1Reconstruction
import PDE.Spaces.Sobolev.Fractional.Integer.Reverse
import PDE.Spaces.Sobolev.GraphSpace.Representatives.Bridge
import PDE.DistributionTheory.TemperedDistribution.Representative.Uniqueness

open Real MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal SchwartzMap

namespace EAS.FrequencyDecomposition

/-- The inhomogeneous high-frequency part has a uniformly continuous representative.
The L² assumption here is only for that part, not for the original velocity. -/
theorem sobolev_uniform_representative {n k : ℕ} (hk : (n : ℝ) < 2 * k)
    (u : GlobalSobolevSpace n k 2) :
    ∃ b : EuclideanSpace ℝ (Fin n) → ℝ,
      UniformContinuous b ∧ u.toFun =ᵐ[volume] b := by
  let U := ofRepresentative u
  let v := SobolevSpace.Fractional.ofWkpSpace U
  obtain ⟨g, hg, _⟩ := PDE.Analysis.Fourier.exists_fourier_memL1_moments_of_memSobolev
    (r := 0) (by simpa using hk) v.memSobolev_toDistr
  let b := Lp.fourierTransformInv g
  have hid (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      (∫ x, φ x • b x) = v.toDistr φ := by
    change (∫ x, φ x • Lp.fourierTransformInv g x) = _
    rw [Lp.coe_fourierTransformInv, PDE.Analysis.Fourier.integral_smul_fourierInv_eq,
      ← hg, fourierInv_fourier_eq]
  have hrep : (b : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      SobolevSpace.Fractional.toL2Fun (Nat.cast_nonneg k) v := by
    apply PDE.ae_eq_of_integral_schwartz_smul_eq b.continuous.locallyIntegrable
      ((Lp.memLp (SobolevSpace.Fractional.toL2Fun (Nat.cast_nonneg k) v)).locallyIntegrable
        (by norm_num))
    intro φ
    rw [hid, SobolevSpace.Fractional.toDistr_eq_toL2Fun (Nat.cast_nonneg k),
      Lp.toTemperedDistribution_apply]
  have hbase : (fun x => (b x).re) =ᵐ[volume] u.toFun := by
    have hu := ofRepresentative_base_ae u
    simp only [domainMeasure, Measure.restrict_univ] at hu
    filter_upwards [hrep, SobolevSpace.Fractional.reOfL2_toL2Fun_ofWkpSpace U, hu] with x hx hy hz
    exact (congrArg Complex.re hx).trans (hy.trans hz)
  exact ⟨fun x => (b x).re, real_inverse_fourier_uniform g, hbase.symm⟩

end EAS.FrequencyDecomposition

#print axioms EAS.FrequencyDecomposition.sobolev_uniform_representative
