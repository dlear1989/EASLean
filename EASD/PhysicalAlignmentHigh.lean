import EASD.FarPhysicalEnergy
import EASD.VelocityIntegratedPDE
open MeasureTheory Metric Set SobolevSpace.Approximation PDE
open scoped Topology
namespace EAS.HomogeneousInterpolation
noncomputable section
variable {n : ℕ} {σ : ℝ}
open EAS.MixedSobolev
open scoped ENNReal
open SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev
variable {k : ℕ}
variable [NeZero n] (hk0 : 0 < k) (hk : (n : ℝ) < 2 * k)
open EAS.HomogeneousEmbedding

def physicalAlignment (σ : ℝ) (ρ : Point n → ℝ) (u : Point n → Point n) (x : Point n) :=
  ∫ y, alignmentIntegrand σ ρ u x y

def alignmentRate (U : VField n k) (R : W^{k,2}(ℝ^n)) : ℝ :=
  nearDataRate hk U R + farDataRate U (baseRepresentative R)

omit [NeZero n] in
theorem farDataRate_nonneg (U : VelocitySpace n k (Point n)) (ρ : Point n → ℝ) :
    0 ≤ farDataRate U ρ :=
  mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

include hk0 in
theorem physical_alignment_high (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VField n k) (R : W^{k,2}(ℝ^n))
      (ρ : Point n → ℝ) (u : Point n → Point n),
      baseRepresentative R =ᵐ[volume] ρ → Continuous ρ → Integrable ρ → ContDiff ℝ 1 u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∃ F : VField n k, (F.val.1 : Point n → Point n) =ᵐ[volume] physicalAlignment σ ρ u ∧
        topWordEnergy F ≤ C * alignmentRate hk U R := by
  obtain ⟨A,hA,hnear⟩ := near_physical_energy hk0 hk hs hd
  obtain ⟨B,hB,hfar⟩ := far_physical_energy hk hs
  refine ⟨max A B,le_max_of_le_left hA,fun U R ρ u hr hc hi hu he => ?_⟩
  obtain ⟨V,hV,hv⟩ := hnear U R ρ u hr hc hi hu he
  obtain ⟨Z,hZ,hz⟩ := hfar U ρ u hi hc.measurable hu.continuous he
  have ha (x : Point n) : |ρ x| ≤ ‖densityBoundedClass hk R‖ :=
    continuous_class_bound _ hc ((densityBoundedClass_ae hk R).symm.trans hr) x
  refine ⟨V+Z,?_,?_⟩
  · apply (Lp.coeFn_add V.val.1 Z.val.1).trans
    filter_upwards [hV,hZ] with x h1 h2
    rw [Pi.add_apply,h1,h2]
    exact (physical_alignment_split hs hd hi ha hu.continuous
      (continuous_class_bound _ hu.continuous he) x).2.symm
  · have hm : farDataRate U (baseRepresentative R) = farDataRate U ρ := by
      unfold farDataRate
      rw [integral_congr_ae (show (fun y => |baseRepresentative R y|) =ᵐ[volume] fun y => |ρ y| from
        hr.mono fun _ h => congrArg abs h)]
    rw [alignmentRate,hm,mul_add]
    exact (velocity_energy_triangle V Z).trans (add_le_add
      (hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (nearDataRate_nonneg hk U R)))
      (hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (farDataRate_nonneg U ρ))))

include hk0 in
theorem alignment_high_sobolev (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VField n k) (R : W^{k,2}(ℝ^n)),
      Integrable (baseRepresentative R) →
      ∃ (ρ : Point n → ℝ) (u : Point n → Point n) (F : VField n k),
        baseRepresentative R =ᵐ[volume] ρ ∧ Continuous ρ ∧
        (U.val.1 : Point n → Point n) =ᵐ[volume] u ∧ ContDiff ℝ 1 u ∧
        (F.val.1 : Point n → Point n) =ᵐ[volume] physicalAlignment σ ρ u ∧
        topWordEnergy F ≤ C * alignmentRate hk U R := by
  obtain ⟨C,hC,hb⟩ := physical_alignment_high hk0 hk hs hd
  refine ⟨C,hC,fun U R hi => ?_⟩
  obtain ⟨ρ,hρ,hr⟩ := EAS.FrequencyDecomposition.sobolev_uniform_representative hk (toRepresentative R)
  have he : baseRepresentative R =ᵐ[volume] ρ := hr
  obtain ⟨u,_,hu,hU⟩ := velocity_regular_representative (r := 1) (by push_cast; linarith) U
  have hc : ContDiff ℝ 1 u := by simpa using hu
  obtain ⟨F,hF,hb'⟩ := hb U R ρ u he hρ.continuous (hi.congr he) hc hU
  exact ⟨ρ,u,F,he,hρ.continuous,hU,hc,hF,hb'⟩

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.farDataRate_nonneg
#print axioms EAS.HomogeneousInterpolation.physical_alignment_high
#print axioms EAS.HomogeneousInterpolation.alignment_high_sobolev
