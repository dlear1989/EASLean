import EASD.StrongVelocitySource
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

theorem BoundedLimit.uFirst (t : ℝ) (i j : Fin n) :
    ⇑(homogeneousGradientBaseCLM (orderBound hk) j (mapHomogeneous (EuclideanSpace.proj i)
      (w.state t).2)) =ᵐ[volume] liftSlab b.ht.le (slabPartial [j] (fun z => p.velocity z i)) t := by
  let V := w.field t i
  have ha : baseRepresentative V =ᵐ[volume] (fun x => liftSlab b.ht.le p.velocity t x i) :=
    (wholeSpaceRowCLM_ae ∞ _).symm.trans (w.field_base t i)
  have hc : ContDiff ℝ 1 (fun x => liftSlab b.ht.le p.velocity t x i) :=
    ((p.velocity_limit i).regular (projIcc 0 b.T b.ht.le t)).of_le (by norm_num)
  have hh : ⇑(V.val (singleDerivIndex n j)) =ᵐ[volume] _ := first_ae V j hc ha
  have he := (wholeSpaceRowCLM_ae ∞ ((w.field t i).val (singleDerivIndex n j))).trans hh
  rw [w.field_eq,densityVelocityCoefficients_deriv] at he
  exact he

set_option maxHeartbeats 400000 in
theorem BoundedLimit.force_rep (t : ℝ) : ⇑(w.forceU t).val.1 =ᵐ[volume]
    liftSlab b.ht.le (slabForce σ p.rho p.velocity) t := by
  unfold BoundedLimit.forceU BoundedLimit.state
  let s := projIcc 0 b.T b.ht.le t
  have he : liftSlab b.ht.le (slabForce σ p.rho p.velocity) t =
      physicalAlignment σ (fun x => p.rho (x,s)) (fun x => p.velocity (x,s)) := rfl
  rw [he]
  exact (forceCLM_ae (Nat.succ_pos k) (orderBound hk) hs hd (w.W s).1 (w.W s).2).trans
    (physicalAlignment_congr (w.density s) (w.velocity s))

theorem LocalExtraction.adv_coord (z : Slab n b.T) (i : Fin n) :
    slabAdv p.velocity z i = ∑ j, p.velocity z j * slabPartial [j] (fun y => p.velocity y i) z := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  unfold slabAdv
  rw [fderiv_apply_eq_sum_smul_partialDeriv]
  change L (∑ j, p.velocity z j • PDE.partialDeriv j (fun x => p.velocity (x,z.2)) z.1) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  have h := L.iteratedPartialDeriv_comp (p.regular_velocity z.2) [j] (by simp)
  exact congrArg (p.velocity z j * ·) (congrFun h z.1).symm

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.uFirst
#print axioms EAS.Mild.BoundedLimit.force_rep
#print axioms EAS.Mild.LocalExtraction.adv_coord

