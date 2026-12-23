import EASD.StrongFirst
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

theorem BoundedLimit.density_pair (t : ℝ) (Q : W^{k+1,2}(ℝ^n))
    (hq : DensityDivergenceProduct (orderBound hk) (w.state t).2 (w.rH t) Q) (φ : Test n) :
    densityPair (w.field t) (w.rH t) Q φ =
      tested φ (liftSlab b.ht.le (transportR p.rho p.velocity)) t := by
  let W := fun i : Fin n => wholeSpaceRowCLM ∞ ((w.field t i).val (baseIndex n 1))
  let G := fun i : Fin n => sobolevWordVolumeCLM [i] (w.rH t)
  let A := fun i : Fin n => (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 (W i) (G i)
  let P := sobolevWordVolumeCLM [] Q
  have ha (i : Fin n) : ⇑(A i) =ᵐ[volume] fun x =>
      liftSlab b.ht.le p.velocity t x i * liftSlab b.ht.le (slabPartial [i] p.rho) t x :=
    ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) (W i) (G i)).trans
      ((w.field_base t i).mul (w.rFirst t i))
  have hr : ⇑(-(∑ i, A i) - P) =ᵐ[volume] liftSlab b.ht.le (transportR p.rho p.velocity) t := by
    filter_upwards [Lp.coeFn_sub (-(∑ i, A i)) P,Lp.coeFn_neg (∑ i, A i),
      Lp.coeFn_fun_finsetSum Finset.univ A,ae_all_iff.mpr ha,(density_nil Q).trans hq,
      w.rBase t,ae_all_iff.mpr (w.div_rep t)] with x hx hn hsum hh hp hb hd
    change P x = _ at hp
    rw [hx,Pi.sub_apply,hn,Pi.neg_apply,hsum,hp,hb]
    simp_rw [hh,hd]
    rfl
  have he : densityPair (w.field t) (w.rH t) Q φ = testPairing 2 φ (-(∑ i, A i) - P) := by
    rw [map_sub,map_neg,map_sum]
    rfl
  rw [he,testPairing_apply]
  exact integral_congr_ae (hr.mono fun x hx => congrArg (φ x * ·) hx)

theorem BoundedLimit.rRow_pair (a : DerivIndex n (k+1)) (φ : Test n) (t : ℝ) :
    rowTest φ (w.rRow a t) = (-1:ℝ)^a.toList.length *
      tested (VectorValued.iteratedPartialDerivTest a.toList φ) (liftSlab b.ht.le p.rho) t := by
  rw [BoundedLimit.rRow,word_pair,testPairing_apply]
  exact congrArg (_ * ·) (integral_congr_ae (((density_nil _).trans (w.rBase t)).mono
    fun x hx => congrArg ((VectorValued.iteratedPartialDerivTest a.toList φ) x * ·) hx))

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.density_pair
#print axioms EAS.Mild.BoundedLimit.rRow_pair

