import EASD.MildDensityLap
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


omit [NeZero n] in
theorem lp_sum_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] Mass n) (f : Fin n → Path X T) (s : Icc (0:ℝ) T)
    (b : Fin n → Pt n → ℝ) (hb : ∀ i, ⇑(M (f i s)) =ᵐ[volume] b i) :
    ⇑(M ((∑ i, f i) s)) =ᵐ[volume] fun x => ∑ i, b i x := by
  rw [ContinuousMap.sum_apply,map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hb] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

omit [NeZero n] in
theorem lp_add_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] Mass n) (F D : X) (ε : ℝ) (b c : Pt n → ℝ)
    (hb : ⇑(M F) =ᵐ[volume] b) (hc : ⇑(M D) =ᵐ[volume] c) :
    ⇑(M (F + ε • D)) =ᵐ[volume] fun x => b x + ε * c x := by
  rw [map_add,map_smul]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [hb,hc,Lp.coeFn_smul ε (M D)] with x hx hy hz
  rw [Pi.add_apply,hx,hz,Pi.smul_apply,hy,smul_eq_mul]

theorem mass_rate_ae (hu : ContDiff ℝ (⊤ : ℕ∞) (shiftPath u))
    (q : Spatial u) (s : Icc (0:ℝ) T) (ε : ℝ) :
    ⇑(massClass (ratePath hk0 hk hs hd μ ε u s).1) =ᵐ[volume] fun x =>
      -(∑ i : Fin n, PDE.partialDeriv i (fun y => q.R y s * q.V y s i) x) +
        ε * PDE.laplacian (fun y => q.R y s) x := by
  let M := (ContinuousLinearMap.fst ℝ _ _).comp (observe n k)
  exact @lp_add_rate n (StateSpace n k) _ (stateNormed n k) M
    (easSource hk0 hk hs hd μ u s) (pathLap u s) ε _ _
    (densitySource_ae hk hu q s)
    (@lp_sum_rate n T (StateSpace n k) _ (stateNormed n k) M
      (fun i => derivativePath u [i,i]) s
      (fun i => iteratedPartialDeriv [i,i] (fun y => q.R y s))
      (fun i => density_derivative hk hu q s [i,i]))

end
end EAS.Mild
#print axioms EAS.Mild.lp_sum_rate
#print axioms EAS.Mild.lp_add_rate
#print axioms EAS.Mild.mass_rate_ae

