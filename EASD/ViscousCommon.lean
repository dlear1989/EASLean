import EASD.MildCommonInterval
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




variable [NeZero n] (hk : (n : ℝ) < 2 * k) (hm : (n : ℝ) < 2 * m)
variable {σ ε : ℝ} (hk0 : 0 < k) (hm0 : 0 < m) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)


variable {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)

theorem free_common {Z : StateSpace n k} {W : StateSpace n m}
    (h : observe n k Z = observe n m W) (ε : ℝ)
    (t : Icc (0:ℝ) T) (s : Icc (0:ℝ) U) (he : t.val = s.val) :
    observe n k (freePath hk ε T Z t) = observe n m (freePath hm ε U W s) := by
  rw [free_related hk hm h ε T t]
  change observe n m (freeDensity W.1 (ε*t.val),freeVelocity W.2 (ε*t.val)) = _
  rw [he]
  rfl

theorem viscous_common {Z : StateSpace n k} {W : StateSpace n m}
    (h : observe n k Z = observe n m W)
    {u : Path (StateSpace n k) T} {v : Path (StateSpace n m) U}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    (hv : (easKernel hm0 hm hs hd hε).Solves hU (freePath hm ε U W) v)
    (t : Icc (0:ℝ) T) (s : Icc (0:ℝ) U) (he : t.val = s.val) :
    observe n k (u t) = observe n m (v s) :=
  common_interval (easKernel hk0 hk hs hd hε) hT (easKernel hm0 hm hs hd hε)
    (observe n k) (observe n m) hU (eas_compatible hk hm hk0 hm0 hs hd hε)
    (free_common hk hm h ε) hu hv t s he

theorem viscous_unique {Z : StateSpace n k} {u v : Path (StateSpace n k) T}
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) u)
    (hv : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T Z) v) :
    u = v :=
  (easKernel hk0 hk hs hd hε).unique_solution hT hu hv

end
end EAS.Mild
#print axioms EAS.Mild.free_common
#print axioms EAS.Mild.viscous_common
#print axioms EAS.Mild.viscous_unique