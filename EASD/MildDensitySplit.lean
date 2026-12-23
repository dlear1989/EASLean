import EASD.MildMassRate
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open SobolevSpace.Approximation Filter
open PDE HeatEquation.WholeSpace
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation EAS.UniformTime
local notation "Pt" => EAS.MixedSobolev.Point
open scoped ENNReal Sobolev Topology
namespace EAS.Mild
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {n k m : ℕ} {t : ℝ}
open scoped Convolution

attribute [local instance] stateNormed
local instance (n k : ℕ) (T : ℝ) : NormedSpace ℝ (Path (StateSpace n k) T) :=
  @pathNormed (StateSpace n k) _ (stateNormed n k) T
variable {T ε : ℝ} (hT : 0 ≤ T) [NeZero n] (hk : (n : ℝ) < 2 * k)
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}
variable {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ) {v : Path (StateSpace n k) T}


omit [NeZero n] in
theorem split_flux {f : Pt n → ℝ} {b : Pt n → Pt n}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : Pt n) :
    (∑ i : Fin n, PDE.partialDeriv i (fun y => f y * b y i) x) =
      (∑ i : Fin n, b x i * PDE.partialDeriv i f x) +
        f x * ∑ i : Fin n, PDE.partialDeriv i (fun y => b y i) x := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : DifferentiableAt ℝ (fun y => b y i) x :=
    (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).differentiableAt.comp x
      (hb.differentiable (by simp) x)
  rw [PDE.partialDeriv_mul (hf.differentiable (by simp) x) h]
  ring

theorem divergence_rep (U : VField n k) {b : Pt n → Pt n}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (he : ⇑U.val.1 =ᵐ[volume] b) (i : Fin n) :
    ⇑(divergenceCoefficient hk U i).val.1 =ᵐ[volume]
      PDE.partialDeriv i (fun y => b y i) := by
  rw [divergenceCoefficient,homogeneousGradientCLM_base]
  exact advection_coordinate hk U hb he i i

theorem product_rep (U : VField n k) (S Q : W^{k,2}(ℝ^n)) {b : Pt n → Pt n} {f : Pt n → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (he : ⇑U.val.1 =ᵐ[volume] b)
    (hf : baseRepresentative S =ᵐ[volume] f) (hp : DensityDivergenceProduct hk U S Q) :
    ⇑(sobolevWordVolumeCLM [] Q) =ᵐ[volume]
      fun x => f x * ∑ i : Fin n, PDE.partialDeriv i (fun y => b y i) x := by
  refine (density_nil Q).trans (hp.trans ?_)
  filter_upwards [hf,ae_all_iff.mpr (divergence_rep hk U hb he)] with x hx hh
  rw [hx]
  exact congrArg (fun z => f x * z) (Finset.sum_congr rfl fun i _ => hh i)

end
end EAS.Mild
#print axioms EAS.Mild.split_flux
#print axioms EAS.Mild.divergence_rep
#print axioms EAS.Mild.product_rep

