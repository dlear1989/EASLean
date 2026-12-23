import EASD.MildDensitySplit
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


theorem density_equation_of_rep (hk0 : 0 < k) (U : VField n k)
    (R V : W^{k+2,2}(ℝ^n)) (Q : W^{k,2}(ℝ^n)) {b : Pt n → Pt n} {f : Pt n → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (he : ⇑U.val.1 =ᵐ[volume] b)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hr : baseRepresentative R =ᵐ[volume] f)
    (hq : ⇑(sobolevWordVolumeCLM [] Q) =ᵐ[volume]
      fun x => f x * ∑ i : Fin n, PDE.partialDeriv i (fun y => b y i) x)
    (hv : baseRepresentative V =ᵐ[volume] fun x =>
      -(∑ i : Fin n, PDE.partialDeriv i (fun y => f y * b y i) x) +
        ε * PDE.laplacian f x) :
    RegularizedDensityPDE (densityVelocityCoefficients hk U) R V Q ε := by
  let D := fun P : W^{k+2,2}(ℝ^n) => lowerOrderCLM (show k ≤ k+2 by omega) P
  let W := fun i : Fin n => wholeSpaceRowCLM ∞
    ((densityVelocityCoefficients hk U i).val (baseIndex n 1))
  let G := fun i : Fin n => sobolevWordVolumeCLM [i] (D R)
  let A := fun i : Fin n => (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 (W i) (G i)
  let L := sobolevWordVolumeCLM [] (regularizedDensityLaplacianCLM R)
  let P := sobolevWordVolumeCLM [] Q
  have hr' : baseRepresentative (D R) =ᵐ[volume] f := by
    unfold D
    rw [baseRepresentative_lowerOrderCLM]
    exact hr
  have ha (i : Fin n) : ⇑(A i) =ᵐ[volume] fun x => b x i * PDE.partialDeriv i f x := by
    have hw : ⇑(W i) =ᵐ[volume] fun x => b x i := by
      unfold W
      rw [densityVelocityCoefficients_base]
      let J := (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ)
      exact (J.coeFn_compLpL U.val.1).trans (he.mono fun _ h => congrArg J h)
    refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (W i) (G i)).trans ?_
    exact hw.mul (sobolevWordVolumeCLM_smooth_ae (D R) f hf hr' [i] (by simp; omega))
  have hV : sobolevWordVolumeCLM [] (D V) = -(∑ i, A i) + ε • L - P := by
    apply Lp.ext
    refine (density_nil _).trans ?_
    unfold D
    rw [baseRepresentative_lowerOrderCLM]
    refine hv.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
    filter_upwards [Lp.coeFn_add (-(∑ i, A i)) (ε • L), Lp.coeFn_neg (∑ i, A i),
      Lp.coeFn_fun_finsetSum Finset.univ A, Lp.coeFn_smul ε L, ae_all_iff.mpr ha,
      lap_smooth R hf hr,hq] with x hx hn hsum hs' ha' hl hp
    change L x = _ at hl
    change P x = _ at hp
    have hsum' := hsum.trans (Finset.sum_congr rfl fun i _ => ha' i)
    rw [Pi.sub_apply,hx,Pi.add_apply,hn,Pi.neg_apply,hsum',hs',Pi.smul_apply,
      smul_eq_mul,hl,hp,split_flux hf hb]
    ring
  intro φ
  rw [show sobolevWordVolumeCLM [] (lowerOrderCLM (show k ≤ k+2 by omega) V) = _
    from hV,map_sub,map_add,map_neg,map_sum,map_smul,smul_eq_mul]
  rfl

end
end EAS.Mild
#print axioms EAS.Mild.density_equation_of_rep

