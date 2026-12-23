import EASD.IntervalRegular
import EASD.MildDerivativePath
import EASD.NearRepresentatives
open Set MeasureTheory
namespace EAS.DMirror
variable {n : ℕ}
noncomputable def reflectCoord (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i = j then -y i else y i)

noncomputable def originConvolution {d : ℕ} (σ : ℝ) (ρ : OriginSpace d → ℝ) : ℝ :=
  ∫ y, ‖y‖ ^ (-σ) * ρ y

namespace ClassicalInterval
noncomputable def longitudinal {d : ℕ} {T : ℝ} (f : Fields d T) (s : Icc (0 : ℝ) T) : ℝ :=
  (f.velocityDeriv s 0 (EuclideanSpace.single (0 : Fin (d + 1)) 1)) 0

noncomputable def initialCompression {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (σ : ℝ) (f : Fields d T) : ℝ :=
  longitudinal f ⟨0, le_rfl, hT⟩ + EAS.DMirror.originConvolution σ (f.density ⟨0, le_rfl, hT⟩)

end ClassicalInterval
end EAS.DMirror

namespace EAS.Mild
/-- The type of ClassicalBlowup.time_bound from EASLean 892face.
It is a parameter of the assembly theorem, never an axiom. -/
def CompactBound : Prop := ∀ {d : ℕ} {T σ : ℝ} {hT : 0 ≤ T}
    (sol : EAS.DMirror.ClassicalInterval.Solution d T hT σ)
    (_hr : EAS.DMirror.ClassicalDensityW11.Regular sol.fields)
    (_hσ : 0 < σ) (_hdim : σ < (d : ℝ) + 1)
    (_hρinit : ∀ x, 0 ≤ sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (_hρsym : ∀ j x, sol.fields.density ⟨0, le_rfl, hT⟩ (EAS.DMirror.reflectCoord j x) = sol.fields.density ⟨0, le_rfl, hT⟩ x)
    (_husym : ∀ j x, sol.fields.velocity ⟨0, le_rfl, hT⟩ (EAS.DMirror.reflectCoord j x) =
      EAS.DMirror.reflectCoord j (sol.fields.velocity ⟨0, le_rfl, hT⟩ x))
    (_houtinit : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (sol.fields.velocity ⟨0, le_rfl, hT⟩ x) j.succ)
    (_hzero : EAS.DMirror.ClassicalInterval.initialCompression hT σ sol.fields < 0),
    T < 1 / (-EAS.DMirror.ClassicalInterval.initialCompression hT σ sol.fields)
end EAS.Mild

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

open EAS.DMirror
open scoped BoundedContinuousFunction
variable {d : ℕ} {σ : ℝ} {Z : StateSpace (d+1) (k+1)}
    (hk : ((d+1 : ℕ) : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < (d+1 : ℕ))
    (c : EulerPath σ Z T)

def compressionAt (σ : ℝ) (r : OriginSpace d → ℝ) (v : OriginSpace d → OriginSpace d) :=
  (fderiv ℝ v 0 (EuclideanSpace.single (0 : Fin (d+1)) 1)) 0 + originConvolution σ r

structure BreakdownData (σ : ℝ) (r : OriginSpace d → ℝ) (v : OriginSpace d → OriginSpace d) : Prop where
  even : ∀ j x, r (reflectCoord j x) = r x
  parity : ∀ j x, v (reflectCoord j x) = reflectCoord j (v x)
  outward : ∀ j : Fin d, ∀ x, 0 ≤ x j.succ * (v x) j.succ
  negative : compressionAt σ r v < 0

include hk hs hd c
theorem EulerPath.bound_of_compact (H : CompactBound) (hp : NonnegativeData Z)
    (hi : BreakdownData σ (lifeRho σ Z 0) (lifeVel σ Z 0)) :
    T < 1 / (-compressionAt σ (lifeRho σ Z 0) (lifeVel σ Z 0)) := by
  obtain ⟨sol,hm,hr⟩ := c.regular_solution hk hs hd
  let a : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr c.positive.le⟩
  obtain ⟨r,v,_,g,_⟩ := hm a
  obtain ⟨r',v'⟩ := life_fields_eq hk hs hd c a.property
  have er : ⇑(sol.fields.density a) = lifeRho σ Z 0 := r.trans r'.symm
  have ev : ⇑(sol.fields.velocity a) = lifeVel σ Z 0 := v.trans v'.symm
  dsimp only [a] at r g er ev v'
  have he : ClassicalInterval.initialCompression c.positive.le σ sol.fields =
      compressionAt σ (lifeRho σ Z 0) (lifeVel σ Z 0) := by
    unfold ClassicalInterval.initialCompression ClassicalInterval.longitudinal compressionAt
    rw [er,g,v']
  rw [← he]
  apply H sol hr hs (by simpa using hd)
  · intro x
    rw [r]
    exact c.positive_data hk hs hd hp 0 a.property x
  · rw [er]
    exact hi.even
  · rw [ev]
    exact hi.parity
  · rw [ev]
    exact hi.outward
  · rw [he]
    exact hi.negative

end
end EAS.Mild
#print axioms EAS.Mild.EulerPath.bound_of_compact

