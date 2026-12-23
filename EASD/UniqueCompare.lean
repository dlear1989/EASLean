import EASD.UniqueRegular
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

variable [NeZero n] {σ : ℝ} {Z : StateSpace n (k+1)} (c : EulerPath σ Z T)

variable {S : ℝ} {Y : StateSpace n (k+1)} (b : EulerPath σ Y S)
omit [NeZero n] in
theorem EulerPath.same_at (s : Icc (0:ℝ) T) (z : Icc (0:ℝ) S) :
    c.W s = b.W z ↔ c.rho s = b.rho z ∧ c.vel s = b.vel z := by
  constructor
  · intro he
    have hr := c.density s
    have hu := c.velocity s
    rw [he] at hr hu
    exact ⟨Measure.eq_of_ae_eq (hr.symm.trans (b.density z))
      (c.spaceR s).continuous (b.spaceR z).continuous,
      Measure.eq_of_ae_eq (hu.symm.trans (b.velocity z))
      (c.spaceV s).continuous (b.spaceV z).continuous⟩
  · rintro ⟨hr,hu⟩
    have ha := c.density s
    have hb := c.velocity s
    rw [hr] at ha
    rw [hu] at hb
    exact Prod.ext (density_ext (Lp.ext (ha.trans (b.density z).symm)))
      (velocity_ext (Lp.ext (hb.trans (b.velocity z).symm)))

theorem EulerPath.agree_from (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)
    (s : Icc (0:ℝ) T) (z : Icc (0:ℝ) S) (hi : c.W s = b.W z)
    (d : ℝ) (hd0 : 0 ≤ d) (ht : (s:ℝ)+d ≤ T) (hz : (z:ℝ)+d ≤ S) :
    c.W ⟨s+d,add_nonneg s.property.1 hd0,ht⟩ =
      b.W ⟨z+d,add_nonneg z.property.1 hd0,hz⟩ := by
  obtain ⟨K,hK⟩ := c.regular hk
  obtain ⟨L,hL⟩ := b.regular hk
  obtain ⟨hr,hu⟩ := (c.same_at b s z).mp hi
  apply (c.same_at b _ _).mpr
  exact euler_unique hs hd ((hK _ (le_max_left K L)).shift s.property.1 ht)
    ((hL _ (le_max_right K L)).shift z.property.1 hz)
    (by simpa using hr) (by simpa using hu) d (right_mem_Icc.mpr hd0)

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.same_at
#print axioms EAS.Mild.EulerPath.agree_from

