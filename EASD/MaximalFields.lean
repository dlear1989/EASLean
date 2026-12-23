import EASD.MomentGlobal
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

def live (σ : ℝ) (Z : StateSpace n (k+1)) :=
  {t : ℝ | ∃ T ∈ lifetimes σ Z, t ∈ Icc (0:ℝ) T}

def lifeFields (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) :
    (Pt n → ℝ) × (Pt n → Pt n) := by
  classical
  exact if h : ∃ T, ∃ _ : EulerPath σ Z T, t ∈ Icc (0:ℝ) T then
    (h.choose_spec.choose.rho t,h.choose_spec.choose.vel t) else 0

def lifeRho (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) := (lifeFields σ Z t).1
def lifeVel (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) := (lifeFields σ Z t).2

include hk hs hd
theorem life_fields_eq (c : EulerPath σ Z T) (j : t ∈ Icc (0:ℝ) T) :
    lifeRho σ Z t = c.rho t ∧ lifeVel σ Z t = c.vel t := by
  have he : ∃ S, ∃ _ : EulerPath σ Z S, t ∈ Icc (0:ℝ) S := ⟨T,c,j⟩
  unfold lifeRho lifeVel lifeFields
  rw [dite_eq_left he]
  exact (EulerPath.same_at _ c _ _).mp
    (EulerPath.same_time hk hs hd he.choose_spec.choose c he.choose_spec.choose_spec j)

theorem live_eq (hp : NonnegativeData Z) (hL : IsLUB (lifetimes σ Z) L) :
    live σ Z = Ico (0:ℝ) L := by
  ext r
  constructor
  · rintro ⟨U,⟨c⟩,j⟩
    obtain ⟨V,hv,h⟩ := lifetime_later hk hs hd hp c
    exact ⟨j.1,j.2.trans_lt (h.trans_le (hL.1 hv))⟩
  · intro j
    obtain ⟨U,h,hu⟩ := below_lifetime hL j.2
    exact ⟨U,hu,j.1,h.le⟩

theorem live_cover (hp : NonnegativeData Z) (j : t ∈ live σ Z) :
    ∃ U, ∃ _ : EulerPath σ Z U, t ∈ Ico (0:ℝ) U := by
  obtain ⟨T,⟨c⟩,a⟩ := j
  obtain ⟨U,⟨d⟩,h⟩ := lifetime_later hk hs hd hp c
  exact ⟨U,d,a.1,a.2.trans_lt h⟩

end
end EAS.Mild
#print axioms EAS.Mild.life_fields_eq
#print axioms EAS.Mild.live_eq
#print axioms EAS.Mild.live_cover

