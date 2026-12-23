import EASD.MaximalRegular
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

include hk hs hd
theorem maximal_alternative (hp : NonnegativeData Z) :
    live σ Z = Ici 0 ∨
      ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
        (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤ := by
  rcases lifetime_dichotomy hk hs hd hp with h | ⟨U,hu,hL,_⟩
  · left
    ext s
    obtain ⟨T,ht,hj⟩ := h s
    exact ⟨fun ⟨_,_,a⟩ => a.1,fun j => ⟨T,ht,j,hj.le⟩⟩
  · exact Or.inr ⟨U,hu,hL,live_eq hk hs hd hp hL,maximal_continuation hk hs hd hp hL⟩

/-- Quantitative local solution, compatibility with every competitor, maximal domain
and the continuation criterion for the spatial essential supremum. -/
theorem local_to_maximal :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : StateSpace n (k+1), NonnegativeData Z →
      Nonempty (ClassicalEuler σ Z (1/(2*C*initialSize Z))) ∧
      (∀ U : ℝ, ∀ b : EulerPath σ Z U, ∀ s : Icc (0:ℝ) U,
        s.val ∈ live σ Z ∧ lifeState σ Z s = b.W s ∧
          lifeRho σ Z s = b.rho s ∧ lifeVel σ Z s = b.vel s) ∧
      ContinuousOn (lifeState σ Z) (live σ Z) ∧ lifeState σ Z 0 = Z ∧
      (live σ Z = Ici 0 ∨
        ∃ L : ℝ, 0 < L ∧ IsLUB (lifetimes σ Z) L ∧ live σ Z = Ico 0 L ∧
          (∫⁻ s in Ico (0:ℝ) L, eLpNorm (fderiv ℝ (lifeVel σ Z s)) ∞ volume) = ⊤) := by
  obtain ⟨C,hC,h⟩ := local_classical_existence hk hs hd
  refine ⟨C,hC,fun Y hp => ?_⟩
  obtain ⟨a,b⟩ := maximal_strong hk hs hd hp
  refine ⟨h Y hp,?_,a,b,maximal_alternative hk hs hd hp⟩
  exact fun U c s => ⟨⟨U,⟨c⟩,s.property⟩,lifeState_eq hk hs hd c s.property,
    life_fields_eq hk hs hd c s.property⟩

end
end EAS.Mild
#print axioms EAS.Mild.maximal_alternative
#print axioms EAS.Mild.local_to_maximal

