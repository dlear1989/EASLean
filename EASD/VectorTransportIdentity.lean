import EASD.SmoothTransportCommutator
import EASD.VectorHomogeneousInterpolation

open MeasureTheory SobolevSpace
open scoped ENNReal

namespace EAS.HomogeneousInterpolation
noncomputable section

/-- Finite sums commute with ordered derivatives through the available order. -/
theorem iterated_partial_finset_sum {n : ℕ} {ι : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    (f : ι → Point n → F) (α : List (Fin n))
    (hf : ∀ i ∈ s, ContDiff ℝ α.length (f i)) :
    PDE.iteratedPartialDeriv α (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, PDE.iteratedPartialDeriv α (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x
    exact PDE.iteratedPartialDeriv_zero α x
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, ContDiff ℝ α.length (f j) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hs : ContDiff ℝ α.length (fun x => ∑ j ∈ s, f j x) := ContDiff.sum hfs
    simp only [Finset.sum_insert hi]
    have hadd : PDE.iteratedPartialDeriv α (f i + (fun x => ∑ j ∈ s, f j x)) =
        fun x => PDE.iteratedPartialDeriv α (f i) x +
          PDE.iteratedPartialDeriv α (fun x => ∑ j ∈ s, f j x) x :=
      PDE.iteratedPartialDeriv_add_of_contDiff α hfi hs
    rw [show (fun x => f i x + ∑ j ∈ s, f j x) = f i + (fun x => ∑ j ∈ s, f j x) from rfl,
      hadd, ih hfs]

/-- Coordinate projection commutes with smooth mixed derivatives. -/
theorem iterated_partial_coordinate {n : ℕ} (u : Point n → Point n)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (α : List (Fin n)) (l : Fin n) (x : Point n) :
    PDE.iteratedPartialDeriv α u x l = PDE.iteratedPartialDeriv α (fun y => u y l) x := by
  have h := (EuclideanSpace.proj l : Point n →L[ℝ] ℝ).iteratedPartialDeriv_comp
    (hu.of_le (by simp)) α le_rfl
  exact (congrFun h x).symm

theorem partial_coordinate {n : ℕ} (u : Point n → Point n)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i l : Fin n) (x : Point n) :
    PDE.partialDeriv i u x l = PDE.partialDeriv i (fun y => u y l) x :=
  iterated_partial_coordinate u hu [i] l x

/-- The actual directional transport of a vector field. -/
def vectorAdvection {n : ℕ} (u v : Point n → Point n) (x : Point n) : Point n :=
  ∑ i : Fin n, u x i • PDE.partialDeriv i v x

theorem vectorAdvection_coordinate {n : ℕ} (u v : Point n → Point n)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (l : Fin n) (x : Point n) :
    vectorAdvection u v x l = ∑ i : Fin n, u x i * PDE.partialDeriv i (fun y => v y l) x := by
  change (EuclideanSpace.proj l : Point n →L[ℝ] ℝ) (∑ i : Fin n, u x i • PDE.partialDeriv i v x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change u x i * (PDE.partialDeriv i v x) l = _
  rw [partial_coordinate v hv i l x]

theorem vectorAdvection_smooth {n : ℕ} (u v : Point n → Point n)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (vectorAdvection u v) := by
  apply ContDiff.sum
  intro i _
  exact ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).contDiff.comp hu).smul
    (PDE.contDiff_top_iteratedPartialDeriv hv [i])

/-- Coordinate identity for the actual vector transport commutator; each entry
is a finite sum of the scalar directional commutators already estimated. -/
theorem vector_transport_commutator_coordinate {n : ℕ} (u v : Point n → Point n)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (α : List (Fin n)) (l : Fin n) (x : Point n) :
    (PDE.iteratedPartialDeriv α (vectorAdvection u v) x -
      vectorAdvection u (PDE.iteratedPartialDeriv α v) x) l =
      ∑ i : Fin n,
        (PDE.iteratedPartialDeriv α (fun y => u y i * PDE.partialDeriv i (fun z => v z l) y) x -
          u x i * PDE.partialDeriv i (PDE.iteratedPartialDeriv α (fun y => v y l)) x) := by
  have hda : ContDiff ℝ (⊤ : ℕ∞) (PDE.iteratedPartialDeriv α v) :=
    PDE.contDiff_top_iteratedPartialDeriv hv α
  have hadv : (fun y => vectorAdvection u v y l) =
      fun y => ∑ i : Fin n, u y i * PDE.partialDeriv i (fun z => v z l) y :=
    funext (vectorAdvection_coordinate u v hv l)
  have hdv : (fun y => PDE.iteratedPartialDeriv α v y l) =
      PDE.iteratedPartialDeriv α (fun y => v y l) :=
    funext (iterated_partial_coordinate v hv α l)
  change (PDE.iteratedPartialDeriv α (vectorAdvection u v) x) l -
    (vectorAdvection u (PDE.iteratedPartialDeriv α v) x) l = _
  rw [iterated_partial_coordinate _ (vectorAdvection_smooth u v hu hv),
    hadv, vectorAdvection_coordinate _ _ hda, hdv]
  have hsum := iterated_partial_finset_sum Finset.univ
    (fun i y => u y i * PDE.partialDeriv i (fun z => v z l) y) α (fun i _ => by
      exact (((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).contDiff.comp hu).mul
        (PDE.contDiff_top_iteratedPartialDeriv
          ((EuclideanSpace.proj l : Point n →L[ℝ] ℝ).contDiff.comp hv) [i])).of_le (by simp))
  rw [hsum, Finset.sum_sub_distrib]

end
end EAS.HomogeneousInterpolation

#print axioms EAS.HomogeneousInterpolation.iterated_partial_finset_sum
#print axioms EAS.HomogeneousInterpolation.iterated_partial_coordinate
#print axioms EAS.HomogeneousInterpolation.vectorAdvection_coordinate
#print axioms EAS.HomogeneousInterpolation.vector_transport_commutator_coordinate
