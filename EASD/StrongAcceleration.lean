import EASD.StrongVelocityField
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

def LocalExtraction.accCoord (i : Fin n) (t : ℝ) (x : Pt n) :=
  p.acceleration (slabAt b.ht.le x t) i
def LocalExtraction.velCoord (i : Fin n) (t : ℝ) (x : Pt n) :=
  p.velocity (slabAt b.ht.le x t) i

theorem BoundedLimit.velocity_base_pair (t : ℝ) (i : Fin n) (φ : Test n) :
    baseTestU (w.state t).2 i φ = tested φ (p.velCoord i) t := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : ⇑(mapHomogeneous L (w.state t).2).val.1 =ᵐ[volume] p.velCoord i t :=
    (L.coeFn_compLpL (w.state t).2.val.1).trans ((w.velocity _).mono fun _ h => congrArg L h)
  rw [baseTestU,testPairing_apply]
  exact integral_congr_ae (he.mono fun x hx => congrArg (φ x * ·) hx)

theorem BoundedLimit.acc_pair (t : ℝ) (i : Fin n) (φ : Test n) :
    -advTest (orderBound hk) (w.state t).2 i φ + baseTestU (w.forceU t) i φ =
      tested φ (p.accCoord i) t := by
  let U := (w.state t).2
  let W := fun j : Fin n => (mapHomogeneous (EuclideanSpace.proj j) U).val.1
  let G := fun j : Fin n => homogeneousGradientBaseCLM (orderBound hk) j
    (mapHomogeneous (EuclideanSpace.proj i) U)
  let A := fun j : Fin n => (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ ∞ ∞ (W j) (G j)
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  let F := (mapHomogeneous L (w.forceU t)).val.1
  have ha (j : Fin n) : ⇑(A j) =ᵐ[volume] fun x =>
      p.velCoord j t x * liftSlab b.ht.le (slabPartial [j] (fun y => p.velocity y i)) t x := by
    refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=∞) (W j) (G j)).trans ?_
    have he := w.field_base t j
    rw [w.field_eq,densityVelocityCoefficients_base] at he
    exact he.mul (w.uFirst t i j)
  have hf : ⇑F =ᵐ[volume] fun x => liftSlab b.ht.le (slabForce σ p.rho p.velocity) t x i :=
    (L.coeFn_compLpL (w.forceU t).val.1).trans ((w.force_rep t).mono fun _ h => congrArg L h)
  have hr : ⇑(-(∑ j, A j) + F) =ᵐ[volume] p.accCoord i t := by
    filter_upwards [Lp.coeFn_add (-(∑ j, A j)) F,Lp.coeFn_neg (∑ j, A j),
      Lp.coeFn_fun_finsetSum Finset.univ A,ae_all_iff.mpr ha,hf] with x hx hn hsum hh hp
    rw [hx,Pi.add_apply,hn,Pi.neg_apply,hsum,hp]
    simp_rw [hh]
    unfold LocalExtraction.accCoord LocalExtraction.acceleration
    rw [PiLp.add_apply,PiLp.neg_apply,p.adv_coord]
    rfl
  have he : -advTest (orderBound hk) U i φ + baseTestU (w.forceU t) i φ =
      testPairing ∞ φ (-(∑ j, A j) + F) := by
    rw [map_add,map_neg,map_sum]
    rfl
  rw [he,testPairing_apply]
  exact integral_congr_ae (hr.mono fun x hx => congrArg (φ x * ·) hx)

theorem LocalExtraction.accCoord_cont (hp : NonnegativeData Z) (i : Fin n) :
    Continuous (p.accCoord i).uncurry :=
  (EuclideanSpace.proj i : Pt n →L[ℝ] ℝ).continuous.comp
    (lift_cont b.ht.le (p.acceleration_cont hp))

theorem LocalExtraction.velTest_deriv (hp : NonnegativeData Z) (i : Fin n)
    (φ : Test n) (ht : t ∈ Ioo (0:ℝ) b.T) :
    HasDerivAt (tested φ (p.velCoord i)) (tested φ (p.accCoord i) t) t := by
  let L : Pt n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : Continuous (p.velCoord i).uncurry :=
    L.continuous.comp (lift_cont b.ht.le p.cont_velocity)
  refine density_cutoff_hasDerivAt_integral (f:=p.velCoord i) (D:=p.accCoord i)
    isOpen_Ioo φ.contDiff.continuous φ.hasCompactSupport hc.continuousOn
    (p.accCoord_cont hp i).continuousOn ?_ ht
  intro r hr x
  exact L.hasFDerivAt.comp_hasDerivAt r (p.velocity_equation hp x hr)

end
end EAS.Mild
#print axioms EAS.Mild.BoundedLimit.velocity_base_pair
#print axioms EAS.Mild.BoundedLimit.acc_pair
#print axioms EAS.Mild.LocalExtraction.accCoord_cont
#print axioms EAS.Mild.LocalExtraction.velTest_deriv

