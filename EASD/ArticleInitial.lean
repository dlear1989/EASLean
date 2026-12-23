import EASD.CharacteristicPositive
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

/-- Continuous representatives of precisely the two initial Lp classes. -/
structure InitialFields (Z : StateSpace n (k+1)) (r : Pt n → ℝ) (v : Pt n → Pt n) : Prop where
  density : ⇑(massClass Z.1) =ᵐ[volume] r
  velocity : ⇑Z.2.val.1 =ᵐ[volume] v
  rc : Continuous r
  vc : Continuous v
  sign : ∀ x, 0 ≤ r x

variable {r : Pt n → ℝ} {v : Pt n → Pt n}

omit [NeZero n] in
theorem InitialFields.data (a : InitialFields Z r v) : NonnegativeData Z := by
  filter_upwards [a.density] with x h
  rw [h]
  exact a.sign x

include hk hs hd
theorem InitialFields.initial_eq (a : InitialFields Z r v) :
    lifeRho σ Z 0 = r ∧ lifeVel σ Z 0 = v := by
  obtain ⟨U,⟨b⟩⟩ := lifetimes_nonempty hk hs hd a.data
  have j := left_mem_Icc.mpr b.positive.le
  rw [(life_fields_eq hk hs hd b j).1,(life_fields_eq hk hs hd b j).2]
  have hr := b.density ⟨0,j⟩
  have hv := b.velocity ⟨0,j⟩
  rw [b.initial] at hr hv
  exact ⟨Measure.eq_of_ae_eq (hr.symm.trans a.density) (b.spaceR 0).continuous a.rc,
    Measure.eq_of_ae_eq (hv.symm.trans a.velocity) (b.spaceV 0).continuous a.vc⟩

theorem initial_fields_exist (hp : NonnegativeData Z) :
    InitialFields Z (lifeRho σ Z 0) (lifeVel σ Z 0) := by
  obtain ⟨U,⟨b⟩⟩ := lifetimes_nonempty hk hs hd hp
  have j := left_mem_Icc.mpr b.positive.le
  rw [(life_fields_eq hk hs hd b j).1,(life_fields_eq hk hs hd b j).2]
  have hr := b.density ⟨0,j⟩
  have hv := b.velocity ⟨0,j⟩
  rw [b.initial] at hr hv
  exact ⟨hr,hv,(b.spaceR 0).continuous,(b.spaceV 0).continuous,b.positive_data hk hs hd hp 0 j⟩

end
end EAS.Mild
#print axioms EAS.Mild.InitialFields.data
#print axioms EAS.Mild.InitialFields.initial_eq
#print axioms EAS.Mild.initial_fields_exist

