import EASD.AdvectionRegular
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
set_option maxHeartbeats 650000
variable {n k m : ℕ} {t : ℝ}

variable [NeZero n] (hk : (n : ℝ) < 2 * k)

variable {σ ε : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)

/-- Local mild solution at fixed viscosity. One time works for the entire
ball of data. Uniqueness is asserted in the indicated solution ball. -/
theorem viscous_mild_local {M : ℝ} (hM : 0 ≤ M) :
    ∃ T : ℝ, ∃ ht : 0 < T, ∀ Z : StateSpace n k, ‖Z‖ ≤ M →
      ∃! u : Path (StateSpace n k) T, ‖u‖ ≤ 2*M ∧
        (mixedKernel hk0 hk hs hd (advected hk (advectionLift hk (advection_regular hk))) hε).Solves
          ht.le (freePath hk ε T Z) u ∧ u ⟨0,le_rfl,ht.le⟩ = Z :=
  local_of_advection_regular hk hk0 hs hd hε (advection_regular hk) hM

theorem viscous_integrand {r : ℝ} (hr : 0 < r) (Z : StateSpace n k)
    (u : Pt n → Pt n) (hu : ContDiff ℝ 1 u) (he : ⇑Z.2.val.1 =ᵐ[volume] u) :
    let W := (mixedKernel hk0 hk hs hd (advected hk (advectionLift hk (advection_regular hk))) hε).op r Z Z
    ⇑(massClass W.1) =ᵐ[volume] -physicalDiv (ε*r) Z.1 Z.2 ∧
    ⇑W.2.val.1 =ᵐ[volume]
      gaussianFlow (ε*r) (physicalAlignment σ (massClass Z.1) Z.2.val.1) -
      gaussianFlow (ε*r) (vectorAdvection Z.2.val.1 u) := by
  rw [mixedKernel_apply _ _ _ _ _ _ hr]
  let t : PosTime := ⟨ε*r,mul_pos hε hr⟩
  let D := densityDivHeat hk t.property Z.1 Z.2
  let A := alignmentHeat hk0 hk hs hd t.property Z.1 Z.2
  let V := (advected hk (advectionLift hk (advection_regular hk))).op t Z.2 Z.2
  constructor
  · change ⇑(massMap (-D)) =ᵐ[volume] _
    rw [map_neg]
    exact (Lp.coeFn_neg _).trans (densityDivHeat_ae hk t.property Z.1 Z.2).neg
  · change ⇑(baseMap (A - V)) =ᵐ[volume] _
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans ((alignmentHeat_ae hk0 hk hs hd t.property Z.1 Z.2).sub
      (advected_physical hk (advection_regular hk) t Z.2 Z.2 u hu he))

end
end EAS.Mild
#print axioms EAS.Mild.viscous_mild_local
#print axioms EAS.Mild.viscous_integrand