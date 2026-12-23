import EASD.MildEvalTime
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


open scoped Laplacian
def Spatial.rho (q : Spatial u) (hT : 0 ≤ T) (t : ℝ) (x : Pt n) :=
  q.R x (projIcc 0 T hT t)

def Spatial.vel (q : Spatial u) (hT : 0 ≤ T) (t : ℝ) (x : Pt n) :=
  q.V x (projIcc 0 T hT t)

omit [NeZero n] in
theorem flux_classical {f : Pt n → ℝ} {b : Pt n → Pt n}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (ε : ℝ) (x : Pt n) :
    -(∑ i : Fin n, PDE.partialDeriv i (fun y => f y * b y i) x) + ε • PDE.laplacian f x =
      densityScalarEvolution ε f b (PDE.divergence b) x := by
  have hc : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  rw [densityScalarEvolution,split_flux hf hb,hc.coordinate_laplacian_eq_laplacian,
    fderiv_apply_eq_sum_smul_partialDeriv]
  simp only [smul_eq_mul,PDE.divergence]
  ring

omit [NeZero n] in
theorem transport_classical {b : Pt n → Pt n} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (F : Pt n → Pt n) (ε : ℝ) (x : Pt n) :
    (F - vectorAdvection b b) x + ε • PDE.laplacian b x =
      ε • Δ b x - fderiv ℝ b x (b x) + F x := by
  have hc : ContDiffAt ℝ 2 b x := (hb.of_le (by simp)).contDiffAt
  rw [Pi.sub_apply,hc.coordinate_laplacian_eq_laplacian,fderiv_apply_eq_sum_smul_partialDeriv]
  unfold vectorAdvection
  abel

end
end EAS.Mild
#print axioms EAS.Mild.Spatial.rho
#print axioms EAS.Mild.Spatial.vel
#print axioms EAS.Mild.flux_classical
#print axioms EAS.Mild.transport_classical

