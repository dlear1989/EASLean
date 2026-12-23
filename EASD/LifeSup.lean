import EASD.LifeBlowup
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

variable {X E : Type*} [Nonempty X] [NormedAddCommGroup E]
    {f g : X → E} {A : ℝ}

def supSize (f : X → E) := ⨆ x, ‖f x‖

theorem supSize_le (h : ∀ x, ‖f x‖ ≤ A) : supSize f ≤ A := ciSup_le h

omit [Nonempty X] in
theorem le_supSize (h : ∀ x, ‖f x‖ ≤ A) (y : X) : ‖f y‖ ≤ supSize f :=
  le_ciSup (show BddAbove (range fun x => ‖f x‖) from ⟨A,forall_mem_range.mpr h⟩) y

theorem supSize_sub (hf : ∃ B, ∀ x, ‖f x‖ ≤ B) (hg : ∃ B, ∀ x, ‖g x‖ ≤ B)
    (h : ∀ x, ‖f x - g x‖ ≤ A) :
    ‖supSize f - supSize g‖ ≤ A := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    exact supSize_le fun x => (norm_le_norm_sub_add (f x) (g x)).trans
      (add_le_add (h x) (le_supSize hg x))
  · apply sub_le_iff_le_add.mpr
    apply supSize_le
    intro x
    have hh := norm_le_norm_sub_add (g x) (f x)
    rw [norm_sub_rev] at hh
    exact hh.trans (add_le_add (h x) (le_supSize hf x))

theorem supSize_cont {Y D : Type*} [TopologicalSpace Y] [NormedAddCommGroup D]
    {F : Y → X → E} {W : Y → D} (hw : Continuous W)
    (hb : ∀ t, ∃ B, ∀ x, ‖F t x‖ ≤ B)
    (hl : ∀ t s x, ‖F t x - F s x‖ ≤ A*‖W t - W s‖) :
    Continuous (fun t => supSize (F t)) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun t => A*‖W t - W s‖) (𝓝 s) (𝓝 0) := by
    simpa using (hw.continuousAt (x:=s)).tendsto.sub_const (W s) |>.norm.const_mul A
  exact squeeze_zero (fun t => norm_nonneg _)
    (fun t => supSize_sub (hb t) (hb s) (hl t s)) he

end
end EAS.Mild
#print axioms EAS.Mild.supSize_le
#print axioms EAS.Mild.le_supSize
#print axioms EAS.Mild.supSize_sub
#print axioms EAS.Mild.supSize_cont

