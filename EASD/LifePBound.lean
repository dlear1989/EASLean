import EASD.LifePInc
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

open SobolevSpace.GraphSpace.DifferenceQuotient
variable (c : EulerPath σ Z T)

include hk
theorem EulerPath.pRate_cont (M : ℝ) : Continuous (c.pRate M) := by
  obtain ⟨hg,hh⟩ := c.jet_cont hk
  have hp := c.P_cont hk
  unfold EulerPath.pRate
  fun_prop

theorem EulerPath.P_estimate {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ x, |c.rho t x| ≤ M) (j : t ∈ Icc (0:ℝ) T) :
    c.P t ≤ c.P 0 + accum (c.pRate M) t := by
  obtain ⟨K,hK⟩ := c.regular hk
  have h := hK K le_rfl
  have hi (x y) : ‖c.rho 0 x - c.rho 0 y‖ ≤ c.P 0 * ‖x-y‖ := by
    have hl := (c.R_lip hk 0).dist_le_mul x y
    unfold EulerPath.R at hl
    rw [pin_eq c.positive.le (left_mem_Icc.mpr c.positive.le),dist_eq_norm,dist_eq_norm] at hl
    exact hl
  have hp (s) : 0 ≤ c.pRate M s := by
    obtain ⟨hg,hh⟩ := c.jet_pos hk s
    have := c.P_pos hk s
    unfold EulerPath.pRate
    positivity
  unfold EulerPath.P EulerPath.R
  rw [pin_eq c.positive.le j]
  apply supSize_le
  exact variable_gradient (f:=c.rho) (u:=c.vel) (D:=rhoRate c.rho c.vel)
    (U:=K) (c.P_pos hk 0) hp (c.pRate_cont hk M) c.rc
    (fun s hs => (h.pair s hs).rho) hi
    (fun s hs => (h.pair s (Ioo_subset_Icc_self hs)).vel)
    (fun s hs => h.rd s (Ioo_subset_Icc_self hs))
    (fun _ hs => h.toEulerControl.rho_dt hs)
    (fun s hs => c.P_inc hk (Ioo_subset_Icc_self hs) (hb s (Ioo_subset_Icc_self hs))) t j

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.pRate_cont
#print axioms EAS.Mild.EulerPath.P_estimate

