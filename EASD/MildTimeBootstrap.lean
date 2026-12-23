import EASD.MildTimeAlgebra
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
variable {T ε : ℝ} (hT : 0 ≤ T) 
variable {u : Path (StateSpace n k) T}
variable {Z W : StateSpace n k}

variable {hT : 0 ≤ T}

theorem mixed_rate {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : ℝ → X × Y) (a b : X × Y)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun r => ((f r).1,(g r).2)) (a.1,b.2) t :=
  (map_time (ContinuousLinearMap.fst ℝ X Y) f a hf).prodMk
    (map_time (ContinuousLinearMap.snd ℝ X Y) g b hg)

theorem TimeReg.merge (h : TimeReg hT m u) (g : TimeReg hT m v) :
    TimeReg hT m (mergePath u v) := by
  induction m generalizing u v with
  | zero => exact merge_orbit h.space g.space
  | succ m ih =>
    let a := Classical.choose h.2
    have ha := (Classical.choose_spec h.2).1
    have da := (Classical.choose_spec h.2).2
    let b := Classical.choose g.2
    have hb := (Classical.choose_spec g.2).1
    have db := (Classical.choose_spec g.2).2
    refine ⟨merge_orbit h.space g.space,mergePath a b,ih ha hb,?_⟩
    intro t ht
    exact @mixed_rate t (DensitySpace n k) (VField n k) _
      (Submodule.normedSpace (densityGraph n k)) _
      (Submodule.normedSpace (graph n (k+1) (Pt n)))
      (curve hT u) (curve hT v) _ _ (da t ht) (db t ht)

variable [NeZero n] (hk : (n : ℝ) < 2 * k)
    {σ δ : ℝ} (hk0 : 0 < k) (hs : 0 < σ) (hd : σ < n)
    (μ : Mollifier n)

theorem TimeReg.rate (h : TimeReg hT m u) (ε : ℝ) :
    TimeReg hT m (ratePath hk0 hk hs hd μ ε u) := by
  have hf : TimeReg hT m (densitySource hk u) :=
    (h.sum (fun i => derivativePath (stateProduct (stateFlux hk i) u u) [i])
      (fun i => (h.product h _ (stateFlux_shift hk i)).partial [i])).neg
  have ha : TimeReg hT m (advectSource hk μ u) :=
    (h.sum (fun i => stateProduct (stateRow hk μ i) u (derivativePath u [i]))
      (fun i => h.product (h.partial [i]) _ (stateRow_shift hk μ i))).neg
  have hv : TimeReg hT m (velocitySource hk0 hk hs hd μ u) :=
    (h.product h _ (stateAlign_shift hk hk0 hs hd)).add ha
  have hl : TimeReg hT m (pathLap u) :=
    h.sum (fun i => derivativePath u [i,i]) (fun i => h.partial [i,i])
  exact (hf.merge hv).add (hl.smul ε)

theorem mollified_time_regular (hε : 0 < ε) (hδ : 0 < δ) (Z : StateSpace n k)
    (hu : (easKernel hk0 hk hs hd hε).Solves hT (freePath hk ε T (mollifyState μ hδ Z)) u)
    (r : ℕ) : TimeReg hT r u := by
  have hc := shiftPath_smooth hT hk hk0 hs hd hε μ hδ Z hu
  induction r with
  | zero => exact hc
  | succ r ih =>
    exact ⟨hc,ratePath hk0 hk hs hd μ ε u,TimeReg.rate hk hk0 hs hd μ ih ε,
      fun _ ht => mollified_rate hT hk hk0 hs hd hε μ hδ Z hu ht⟩

end
end EAS.Mild
#print axioms EAS.Mild.mixed_rate
#print axioms EAS.Mild.TimeReg.merge
#print axioms EAS.Mild.TimeReg.rate
#print axioms EAS.Mild.mollified_time_regular

