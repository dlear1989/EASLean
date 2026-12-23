import EASD.PhysicalAlignmentHigh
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

omit [NeZero n] in
theorem physicalAlignment_congr {ρ r : Point n → ℝ} {u v : Point n → Point n}
    (hr : ρ =ᵐ[volume] r) (hu : u =ᵐ[volume] v) :
    physicalAlignment σ ρ u =ᵐ[volume] physicalAlignment σ r v := by
  filter_upwards [hu] with x hx
  apply integral_congr_ae
  filter_upwards [hr,hu] with y hy hv
  simp only [alignmentIntegrand,hy,hv,hx]

def alignmentTest (σ : ℝ) (U : VField n k) (R : W^{k,2}(ℝ^n)) (l : Fin n) (ψ : Test n) :=
  ∫ x, ψ x * physicalAlignment σ (baseRepresentative R) U.val.1 x l

def PhysicalVelocityPDE (σ : ℝ) (U : ℝ → VField n k) (R : W^{k,2}(ℝ^n)) (t ε : ℝ) : Prop :=
  ∀ l (ψ : Test n), HasDerivAt (fun s => baseTestU (U s) l ψ)
    (-advTest hk (U t) l ψ + ε * lapTestU (U t) l ψ + alignmentTest σ (U t) R l ψ) t

omit [NeZero n] in
theorem alignmentTest_eq (U F : VField n k) (R : W^{k,2}(ℝ^n))
    (hf : (F.val.1 : Point n → Point n) =ᵐ[volume] physicalAlignment σ (baseRepresentative R) U.val.1)
    (l : Fin n) (ψ : Test n) : baseTestU F l ψ = alignmentTest σ U R l ψ := by
  rw [baseTestU,testPairing_apply]
  apply integral_congr_ae
  let L : Point n →L[ℝ] ℝ := EuclideanSpace.proj l
  filter_upwards [hf,L.coeFn_compLp F.val.1] with x hx h
  exact congrArg (fun q : ℝ => ψ x * q) (h.trans (congrArg L hx))

include hk0 in
theorem physical_velocity_force (hs : 0 < σ) (hd : σ < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : ℝ → VField n k) (R : W^{k,2}(ℝ^n)) (t ε : ℝ),
      Integrable (baseRepresentative R) → PhysicalVelocityPDE hk σ U R t ε →
      ∃ F : VField n k, ViscousVelocityPDE hk U F t ε ∧
        topWordEnergy F ≤ C * alignmentRate hk (U t) R := by
  obtain ⟨C,hC,hb⟩ := alignment_high_sobolev hk0 hk hs hd
  refine ⟨C,hC,fun U R t ε hi hp => ?_⟩
  obtain ⟨ρ,u,F,hr,_,hu,_,hf,hb'⟩ := hb (U t) R hi
  refine ⟨F,fun l ψ => ?_,hb'⟩
  rw [alignmentTest_eq (U t) F R (hf.trans (physicalAlignment_congr hr.symm hu.symm)) l ψ]
  exact hp l ψ

end
end EAS.HomogeneousInterpolation
#print axioms EAS.HomogeneousInterpolation.physicalAlignment_congr
#print axioms EAS.HomogeneousInterpolation.alignmentTest_eq
#print axioms EAS.HomogeneousInterpolation.physical_velocity_force
