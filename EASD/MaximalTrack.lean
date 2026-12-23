import EASD.ArticlePointwise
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

open scoped NNReal
variable {T : ℝ}

variable [NeZero n] {σ S L : ℝ} {Z : StateSpace n (k+1)}
    (hk : (n : ℝ) < 2 * k) (hs : 0 < σ) (hd : σ < n)

def Track (u : ℝ → Pt n → Pt n) (T : ℝ) (x : Pt n) (f : ℝ → Pt n) :=
  f 0 = x ∧ ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt f (u s (f s)) (Icc 0 T) s

def lifeFlow (σ : ℝ) (Z : StateSpace n (k+1)) (t : ℝ) (x : Pt n) : Pt n := by
  classical
  exact if h : ∃ f, Track (lifeVel σ Z) t x f then h.choose t else x

omit [NeZero n] in
theorem Track.unique {u : ℝ → Pt n → Pt n} {x : Pt n} {f g : ℝ → Pt n}
    (hf : Track u T x f) (hg : Track u T x g)
    {A : ℝ≥0} (hu : ∀ s ∈ Icc (0:ℝ) T, LipschitzWith A (u s)) : EqOn f g (Icc 0 T) := by
  have hd {p : ℝ → Pt n} (h : Track u T x p) (s) (j : s ∈ Ico (0:ℝ) T) :
      HasDerivWithinAt p (u s (p s)) (Ici s) s := by
    apply (h.2 s ⟨j.1,j.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds j.2)] with r hr hrt
    exact ⟨j.1.trans hr, hrt.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ)
    (fun s a => (hu s ⟨a.1,a.2.le⟩).lipschitzOnWith)
    (fun s a => (hf.2 s a).continuousWithinAt) (hd hf) (fun _ _ => mem_univ _)
    (fun s a => (hg.2 s a).continuousWithinAt) (hd hg) (fun _ _ => mem_univ _)
    (hf.1.trans hg.1.symm)

include hk hs hd
theorem lifeFlow_eq (b : EulerPath σ Z T) {x : Pt n} {f : ℝ → Pt n}
    (hf : Track b.vel T x f) (j : t ∈ Icc (0:ℝ) T) :
    lifeFlow σ Z t x = f t := by
  obtain ⟨A,hA⟩ := b.vel_bounds hk
  have h (s) (a : s ∈ Icc (0:ℝ) t) := life_fields_eq hk hs hd b
    (show s ∈ Icc (0:ℝ) T from ⟨a.1,a.2.trans j.2⟩)
  have he : Track (lifeVel σ Z) t x f := by
    refine ⟨hf.1,fun s a => ?_⟩
    rw [(h s a).2]
    exact (hf.2 s ⟨a.1,a.2.trans j.2⟩).mono (Icc_subset_Icc_right j.2)
  have ho : ∃ g, Track (lifeVel σ Z) t x g := ⟨f,he⟩
  unfold lifeFlow
  rw [dite_eq_left ho]
  refine Track.unique ho.choose_spec he (A:=A) ?_ (right_mem_Icc.mpr j.1)
  intro s a
  rw [(h s a).2]
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  simpa only [dist_eq_norm] using (hA s ⟨a.1,a.2.trans j.2⟩ y z).1

end
end EAS.Mild
#print axioms EAS.Mild.Track.unique
#print axioms EAS.Mild.lifeFlow_eq

