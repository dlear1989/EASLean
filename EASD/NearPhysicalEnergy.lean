import EASD.NearVectorClass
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

set_option maxHeartbeats 800000 in
theorem near_vector_identity (hs : 0 < σ) (hd : σ < n)
    (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
    {ρ : Point n → ℝ} {u : Point n → Point n} (hr : baseRepresentative R =ᵐ[volume] ρ)
    (hi : Integrable ρ) (hu : ContDiff ℝ 1 u)
    (he : (U.val.1 : Point n → Point n) =ᵐ[volume] u)
    (ha : ∀ x, Integrable (kernelForce (smoothNear σ) ρ u x))
    (f : Lp (Point n) ∞ (volume : Measure (Point n)))
    (hf : (f : Point n → Point n) =ᵐ[volume] nearVector σ ρ u) (j : Fin n) :
    NearGradientIdentity hk σ U R j ((EuclideanSpace.proj j : Point n →L[ℝ] ℝ).compLp f) := by
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj j
  have hc : ContDiff ℝ 1 (fun y => u y j) := L.contDiff.comp hu
  have hb : ((mapHomogeneous L U).val.1 : Point n → ℝ) =ᵐ[volume] fun y => u y j := by
    filter_upwards [L.coeFn_compLp U.val.1,he] with y h h'
    exact h.trans (congrArg L h')
  apply near_gradient_physical hk hs hd U R j hr hi hc hb
  filter_upwards [L.coeFn_compLp f,hf] with x h h'
  exact h.trans ((congrArg L h').trans (nearVector_component x j (ha x)))

include hk0 in
theorem near_physical_energy (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n))
      (ρ : Point n → ℝ) (u : Point n → Point n),
      baseRepresentative R =ᵐ[volume] ρ → Continuous ρ → Integrable ρ → ContDiff ℝ 1 u →
      (U.val.1 : Point n → Point n) =ᵐ[volume] u →
      ∃ V : VelocitySpace n (k+1) (Point n),
        (V.val.1 : Point n → Point n) =ᵐ[volume] nearVector σ ρ u ∧
        topWordEnergy V ≤ C * nearDataRate hk U R := by
  obtain ⟨C,hC,hb⟩ := near_energy_of_test hk0 hk hs hd
  refine ⟨C,hC,fun U R ρ u hr hc hi hu he => ?_⟩
  have ha (x : Point n) : |ρ x| ≤ ‖densityBoundedClass hk R‖ :=
    continuous_class_bound _ hc ((densityBoundedClass_ae hk R).symm.trans hr) x
  obtain ⟨hm,hkF⟩ := nearVector_class hs hd hc.measurable hu.continuous ha
    (continuous_class_bound _ hu.continuous he)
  let f := hm.toLp (nearVector σ ρ u)
  have hf : (f : Point n → Point n) =ᵐ[volume] nearVector σ ρ u := hm.coeFn_toLp
  obtain ⟨V,hV,hv⟩ := hb U R f (near_vector_identity hk hs hd U R hr hi hu he hkF f hf)
  exact ⟨V,by rw [hV]; exact hf,hv⟩

include hk0 in
theorem near_energy_sobolev (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : VelocitySpace n (k+1) (Point n)) (R : W^{k,2}(ℝ^n)),
      Integrable (baseRepresentative R) →
      ∃ (ρ : Point n → ℝ) (u : Point n → Point n) (V : VelocitySpace n (k+1) (Point n)),
        baseRepresentative R =ᵐ[volume] ρ ∧ Continuous ρ ∧
        (U.val.1 : Point n → Point n) =ᵐ[volume] u ∧ ContDiff ℝ 1 u ∧
        (V.val.1 : Point n → Point n) =ᵐ[volume] nearVector σ ρ u ∧
        topWordEnergy V ≤ C * nearDataRate hk U R := by
  obtain ⟨C,hC,hb⟩ := near_physical_energy hk0 hk hs hd
  refine ⟨C,hC,fun U R hi => ?_⟩
  obtain ⟨ρ,hρ,hr⟩ := EAS.FrequencyDecomposition.sobolev_uniform_representative hk (toRepresentative R)
  have he : baseRepresentative R =ᵐ[volume] ρ := hr
  obtain ⟨u,_,hu,hU⟩ := EAS.HomogeneousEmbedding.velocity_regular_representative
    (r := 1) (by push_cast; linarith) U
  have hc : ContDiff ℝ 1 u := by simpa using hu
  obtain ⟨V,hV,hb'⟩ := hb U R ρ u he hρ.continuous (hi.congr he) hc hU
  exact ⟨ρ,u,V,he,hρ.continuous,hU,hc,hV,hb'⟩

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.near_vector_identity
#print axioms EAS.HomogeneousInterpolation.near_physical_energy
#print axioms EAS.HomogeneousInterpolation.near_energy_sobolev
