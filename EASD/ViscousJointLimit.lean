import EASD.ViscousForceLimit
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

variable {X Y W F : Type*} [TopologicalSpace X] [UniformSpace Y] [UniformSpace W] [UniformSpace F]

structure JointLimit (f : ℕ → X → Y) (g : X → Y) : Prop where
  cont : Continuous g
  conv : ∀ K, IsCompact K → TendstoUniformlyOn f g atTop K

variable {f : ℕ → X → Y} {g : X → Y} {u : ℕ → X → W} {v : X → W}

theorem JointLimit.moving (h : JointLimit f g) {K : Set X} (hK : IsCompact K) {x} (hx : x ∈ K) :
    Tendsto (fun z : ℕ × X => f z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (g x)) :=
  ((h.cont.continuousWithinAt).tendsto.comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
      (h.conv K hK).tendstoLocallyUniformlyOn x hx)

theorem JointLimit.of_moving (hc : Continuous g)
    (h : ∀ K, IsCompact K → ∀ x ∈ K,
      Tendsto (fun z : ℕ × X => f z.1 z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 (g x))) : JointLimit f g := by
  refine ⟨hc,fun K hK => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_⟩
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  exact (((hc.continuousWithinAt.tendsto.comp tendsto_snd).prodMk_nhds
    (h K hK x hx))).mono_right (nhds_le_uniformity _)

theorem JointLimit.combine (hf : JointLimit f g) (hu : JointLimit u v) (P : Y → W → F)
    (hp : Continuous P.uncurry) :
    JointLimit (fun j x => P (f j x) (u j x)) (fun x => P (g x) (v x)) :=
  .of_moving (hp.comp (hf.cont.prodMk hu.cont)) fun _ hK _ hx =>
    (hp.tendsto _).comp ((hf.moving hK hx).prodMk_nhds (hu.moving hK hx))

theorem JointLimit.map (hf : JointLimit f g) (P : Y → F) (hp : Continuous P) :
    JointLimit (fun j x => P (f j x)) (fun x => P (g x)) :=
  .of_moving (hp.comp hf.cont) fun _ hK _ hx => (hp.tendsto _).comp (hf.moving hK hx)

theorem joint_const {a : ℕ → Y} {c : Y} (h : Tendsto a atTop (𝓝 c)) :
    JointLimit (fun j (_ : X) => a j) (fun _ => c) :=
  .of_moving continuous_const fun _ _ _ _ => h.comp tendsto_fst

end
end EAS.Mild
#print axioms EAS.Mild.JointLimit.moving
#print axioms EAS.Mild.JointLimit.of_moving
#print axioms EAS.Mild.JointLimit.combine
#print axioms EAS.Mild.JointLimit.map
#print axioms EAS.Mild.joint_const

