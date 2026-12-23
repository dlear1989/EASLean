import EASD.MaximalTheorem

/- Declaration-only copy of the EASLean 892face interface.
   Isolated namespace. No theorems from the 4.35 build are assumed. -/
namespace EAS.DMirror
open MeasureTheory Set Filter
open scoped NNReal Topology BoundedContinuousFunction

abbrev OriginSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

abbrev ClassicalHessian (d : ℕ) :=
  OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d)

abbrev BoundedClassicalHessian (d : ℕ) :=
  @BoundedContinuousFunction (OriginSpace d) (ClassicalHessian d) inferInstance
    (@NormedAddCommGroup.toSeminormedAddCommGroup (ClassicalHessian d) inferInstance).toPseudoMetricSpace

namespace ClassicalDensitySource

noncomputable def source {d : ℕ}
    (ρ : ℝ → (OriginSpace d →ᵇ ℝ))
    (Dρ : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)))
    (u : ℝ → (OriginSpace d →ᵇ OriginSpace d))
    (Du : ℝ → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)))
    (p : ℝ × OriginSpace d) : ℝ :=
  -(Dρ p.1 p.2 (u p.1 p.2)) - ρ p.1 p.2 *
    ∑ j : Fin (d + 1), (Du p.1 p.2 (EuclideanSpace.single j 1)) j

end ClassicalDensitySource

namespace AlignmentIntegrability

noncomputable def alignment {d : ℕ} (σ : ℝ) (ρ v : OriginSpace d → ℝ)
    (x : OriginSpace d) : ℝ :=
  ∫ y, ‖x - y‖ ^ (-σ) * (v y - v x) * ρ y

end AlignmentIntegrability

namespace AlignmentTime

noncomputable def component {d : ℕ} (j : Fin (d + 1))
    (u : OriginSpace d →ᵇ OriginSpace d) : OriginSpace d →ᵇ ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).compLeftContinuousBounded (OriginSpace d) u

end AlignmentTime

namespace ClassicalInterval

structure Fields (d : ℕ) (T : ℝ) where
  density : Icc (0 : ℝ) T → (OriginSpace d →ᵇ ℝ)
  densityDeriv : Icc (0 : ℝ) T → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ))
  velocity : Icc (0 : ℝ) T → (OriginSpace d →ᵇ OriginSpace d)
  velocityDeriv : Icc (0 : ℝ) T → (OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d))
  velocitySecond : Icc (0 : ℝ) T → EAS.DMirror.BoundedClassicalHessian d
  density_continuous : Continuous density
  densityDeriv_continuous : Continuous densityDeriv
  velocity_continuous : Continuous velocity
  velocityDeriv_continuous : Continuous velocityDeriv
  velocitySecond_continuous : Continuous velocitySecond
  density_integrable : ∀ t, Integrable (density t)
  density_L1_continuous : ∀ t, Tendsto (fun r => ∫ y, |density r y - density t y|) (𝓝 t) (𝓝 0)
  density_hasFDerivAt : ∀ t y, HasFDerivAt (density t) (densityDeriv t y) y
  velocity_hasFDerivAt : ∀ t y, HasFDerivAt (velocity t) (velocityDeriv t y) y
  velocityDeriv_hasFDerivAt : ∀ t y, HasFDerivAt (velocityDeriv t) (velocitySecond t y) y

noncomputable def extend {F : Type*} {T : ℝ} (hT : 0 ≤ T) (f : Icc (0 : ℝ) T → F) (s : ℝ) : F :=
  f (projIcc 0 T hT s)

structure Solution (d : ℕ) (T : ℝ) (hT : 0 ≤ T) (σ : ℝ) where
  fields : Fields d T
  density_equation : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt
    (fun z => extend (F := OriginSpace d →ᵇ ℝ) hT fields.density z y)
    (EAS.DMirror.ClassicalDensitySource.source (extend (F := OriginSpace d →ᵇ ℝ) hT fields.density)
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] ℝ)) hT fields.densityDeriv) (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity)
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) hT fields.velocityDeriv) (s, y)) s
  velocity_equation : ∀ s ∈ Ioo 0 T, ∀ x, ∀ j : Fin (d + 1), HasDerivAt
    (fun z => (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity z x) j)
    (EAS.DMirror.AlignmentIntegrability.alignment σ (extend (F := OriginSpace d →ᵇ ℝ) hT fields.density s)
      (EAS.DMirror.AlignmentTime.component j (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity s)) x -
      (extend (F := OriginSpace d →ᵇ (OriginSpace d →L[ℝ] OriginSpace d)) hT fields.velocityDeriv s x (extend (F := OriginSpace d →ᵇ OriginSpace d) hT fields.velocity s x)) j) s

end ClassicalInterval

end EAS.DMirror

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

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

open EAS.DMirror
omit [NeZero n] in
theorem mirror_extend {F : Type*} (hT : 0 ≤ T) (f : Icc (0:ℝ) T → F)
    (j : t ∈ Icc (0:ℝ) T) : ClassicalInterval.extend hT f t = f ⟨t,j⟩ := by
  simp only [ClassicalInterval.extend,projIcc_of_mem hT j]

end
end EAS.Mild
#print axioms EAS.Mild.mirror_extend

