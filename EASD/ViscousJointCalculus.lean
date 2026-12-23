import EASD.ViscousJointLimit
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

theorem joint_sum {X F I : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [Fintype I]
    {f : I → ℕ → X → F} {g : I → X → F} (h : ∀ i, JointLimit (f i) (g i)) :
    JointLimit (fun j x => ∑ i, f i j x) (fun x => ∑ i, g i x) :=
  .of_moving (continuous_finsetSum _ (fun i _ => (h i).cont))
    fun _ hK _ hx => tendsto_finsetSum _ fun i _ => (h i).moving hK hx

omit [NeZero n] in
theorem map_finite_partials (L : Pt n →L[ℝ] ℝ) {f : Pt n → Pt n}
    (hf : ContDiff ℝ m f) (a : List (Fin n)) (ha : a.length ≤ m) :
    iteratedPartialDeriv a (L ∘ f) = L ∘ iteratedPartialDeriv a f := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have hh : a.length < m := ha
    funext x
    simp only [iteratedPartialDeriv,ih hh.le,PDE.partialDeriv,Function.comp_apply]
    have hc : ContDiff ℝ 1 (iteratedPartialDeriv a f) :=
      (contDiff_iteratedPartialDeriv_of_le hf a hh.le).of_le (by exact_mod_cast
        (show 1 ≤ m - a.length by omega))
    have hd := (hc.differentiable one_ne_zero x).hasFDerivAt
    exact congrArg (fun M : Pt n →L[ℝ] ℝ => M (EuclideanSpace.single i 1))
      ((L.comp_hasFDerivAt hd).fderiv)

omit [NeZero n] in
theorem slab_joint {F : Type*} [UniformSpace F] {f : ℕ → Slab n T → F} {g : Slab n T → F}
    (hc : Continuous g) (h : ∀ K, IsCompact K → TendstoUniformlyOn f g atTop (K ×ˢ univ)) :
    JointLimit f g :=
  ⟨hc,fun _ hK => (h _ (hK.image continuous_fst)).mono fun _ hz =>
    ⟨mem_image_of_mem Prod.fst hz,mem_univ _⟩⟩

end
end EAS.Mild
#print axioms EAS.Mild.joint_sum
#print axioms EAS.Mild.map_finite_partials
#print axioms EAS.Mild.slab_joint

