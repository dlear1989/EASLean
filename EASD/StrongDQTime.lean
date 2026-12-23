import EASD.StrongDQ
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
variable {σ δ : ℝ} (hs : 0 < σ) (hd : σ < n) (hε : 0 < ε)
    (μ : Mollifier n) (hδ : 0 < δ)
    {u : Path (StateSpace n (k+1)) T} {v : Path (StateSpace n (k+1)) T}

variable {Z : StateSpace n (k+1)} {hk : (n : ℝ) < 2 * k} {hs : 0 < σ} {hd : σ < n}
  {μ : Mollifier n} (b : TimedFamily hk hs hd μ Z)

variable {b : TimedFamily hk hs hd μ Z} (p : LocalExtraction b)

variable {p : LocalExtraction b} (w : BoundedLimit p)
open scoped NNReal

open SobolevSpace.GraphSpace.DifferenceQuotient
def LocalExtraction.quotRate (i : Fin n) (h t : ℝ) :=
  spatialDQ i h (liftSlab b.ht.le (transportR p.rho p.velocity) t)

theorem LocalExtraction.quot_deriv (i : Fin n) (h : ℝ) (x : Pt n) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (fun s => p.quot i h s x) (p.quotRate i h t x) t :=
  ((p.density_equation (x + coordinateStep i h) ht).sub (p.density_equation x ht)).const_mul h⁻¹

theorem LocalExtraction.quot_eq (i : Fin n) (h t : ℝ) (x : Pt n) :
    p.quotRate i h t x =
      driftR (p.quot i h t) (liftSlab b.ht.le p.velocity t) x +
      sourceDQ i h (liftSlab b.ht.le p.rho t) (liftSlab b.ht.le p.velocity t) x := by
  let r := liftSlab b.ht.le p.rho t
  let v := liftSlab b.ht.le p.velocity t
  have he : liftSlab b.ht.le (transportR p.rho p.velocity) t = driftR r v := by
    funext y
    rw [driftR,fderiv_apply_eq_sum_smul_partialDeriv]
    rfl
  rw [LocalExtraction.quotRate,he]
  exact spatialDQ_transport i h (f:=r)
    (p.density_limit.regular (projIcc 0 b.T b.ht.le t)) v x

omit [NeZero n] in
theorem spatialDQ_cont (i : Fin n) (h : ℝ) {f : ℝ → Pt n → ℝ}
    (hc : Continuous f.uncurry) :
    Continuous (Function.uncurry fun t => spatialDQ i h (f t)) :=
  continuous_const.mul ((hc.comp (continuous_fst.prodMk
    (continuous_snd.add continuous_const))).sub hc)

theorem LocalExtraction.quot_cont (i : Fin n) (h : ℝ) :
    Continuous (p.quot i h).uncurry :=
  spatialDQ_cont i h (lift_cont b.ht.le (p.density_limit.joint [] (by simp)))

theorem LocalExtraction.quotRate_cont (i : Fin n) (h : ℝ) :
    Continuous (p.quotRate i h).uncurry :=
  spatialDQ_cont i h (lift_cont b.ht.le p.transport_limit.cont)

end
end EAS.Mild
#print axioms EAS.Mild.LocalExtraction.quot_deriv
#print axioms EAS.Mild.LocalExtraction.quot_eq
#print axioms EAS.Mild.spatialDQ_cont
#print axioms EAS.Mild.LocalExtraction.quot_cont
#print axioms EAS.Mild.LocalExtraction.quotRate_cont

