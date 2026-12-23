import EASD.UniqueGlobal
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

/-- Competing solution without assumed sign, mass, speed or a priori size bounds. -/
structure EulerPath (σ : ℝ) (Z : StateSpace n (k+1)) (T : ℝ) where
  positive : 0 < T
  W : Path (StateSpace n (k+1)) T
  rho : ℝ → Pt n → ℝ
  vel : ℝ → Pt n → Pt n
  initial : W ⟨0,left_mem_Icc.mpr positive.le⟩ = Z
  density : ∀ t : Icc (0:ℝ) T, ⇑(massClass (W t).1) =ᵐ[volume] rho t
  velocity : ∀ t : Icc (0:ℝ) T, ⇑(W t).2.val.1 =ᵐ[volume] vel t
  spaceR : ∀ t, ContDiff ℝ 1 (rho t)
  spaceV : ∀ t, ContDiff ℝ 2 (vel t)
  rc : Continuous rho.uncurry
  uc : Continuous vel.uncurry
  rateR : Continuous (rhoRate rho vel).uncurry
  equations : ClosedEuler σ T rho vel

variable {σ : ℝ} {Z : StateSpace n (k+1)}

def ClassicalEuler.asPath (c : ClassicalEuler σ Z T) : EulerPath σ Z T :=
  ⟨c.positive,c.W,c.rho,c.vel,c.initial,c.density,c.velocity,c.spaceR,c.spaceV,
    c.jointR [] (by simp),c.jointV [] (by simp),c.rateR,c.equations⟩

theorem EulerPath.bound (c : EulerPath σ Z T) (s : Icc (0:ℝ) T) :
    ‖c.W s‖ ≤ ‖c.W‖ := c.W.norm_coe_le_norm s

theorem EulerPath.speed (c : EulerPath σ Z T) (t : ℝ) (j : t ∈ Icc (0:ℝ) T) (x : Pt n) :
    ‖c.vel t x‖ ≤ ‖c.W‖ :=
  (continuous_class_bound _ (c.spaceV t).continuous (c.velocity ⟨t,j⟩) x).trans
    ((norm_fst_le _).trans ((norm_snd_le _).trans (c.bound ⟨t,j⟩)))

theorem EulerPath.mass_abs (c : EulerPath σ Z T) (t : ℝ) (j : t ∈ Icc (0:ℝ) T) :
    (∫ x, |c.rho t x|) ≤ ‖c.W‖ :=
  (density_L1_representative _ _ (c.density ⟨t,j⟩)).2.le.trans
    ((mass_norm _).trans ((norm_fst_le _).trans (c.bound ⟨t,j⟩)))

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.bound
#print axioms EAS.Mild.EulerPath.speed
#print axioms EAS.Mild.EulerPath.mass_abs

