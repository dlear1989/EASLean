import EASD.IntervalBounded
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open scoped BoundedContinuousFunction
variable (c : EulerPath σ Z T)

omit [NeZero n] in
theorem bounded_of_lp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → Pt n → E} (hc : ∀ s, Continuous (F s))
    {W : Icc (0:ℝ) T → Lp E ∞ (volume : Measure (Pt n))} (hw : Continuous W)
    (he : ∀ s : Icc (0:ℝ) T, ⇑(W s) =ᵐ[volume] F s) :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ E), Continuous f ∧ ∀ s, ⇑(f s) = F s := by
  refine bounded_path (A:=1) hw (fun s => hc s) (fun s =>
    ⟨_,continuous_class_bound _ (hc s) (he s)⟩) ?_
  intro t s x
  rw [one_mul]
  exact continuous_class_bound _ ((hc t).sub (hc s))
    ((Lp.coeFn_sub (W t) (W s)).trans ((he t).sub (he s))) x

omit [NeZero n] in
theorem EulerPath.bounded_vel :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ Pt n), Continuous f ∧ ∀ s, ⇑(f s) = c.vel s :=
  bounded_of_lp (fun s => (c.spaceV s).continuous)
    (baseMap.continuous.comp c.W.continuous.snd) c.velocity

include hk in
theorem EulerPath.bounded_rho :
    ∃ f : Icc (0:ℝ) T → (Pt n →ᵇ ℝ), Continuous f ∧ ∀ s, ⇑(f s) = c.rho s := by
  refine bounded_of_lp (fun s => (c.spaceR s).continuous)
    ((sobolevBoundedBaseCLM (orderBound hk)).continuous.comp
      (densityHGraphCLM.continuous.comp c.W.continuous.fst)) ?_
  exact fun s => (sobolevBoundedBaseCLM_ae (orderBound hk) _).trans
    ((mass_base (c.W s).1).symm.trans (c.density s))

end
end EAS.Mild
#print axioms EAS.Mild.bounded_of_lp
#print axioms EAS.Mild.EulerPath.bounded_vel
#print axioms EAS.Mild.EulerPath.bounded_rho

