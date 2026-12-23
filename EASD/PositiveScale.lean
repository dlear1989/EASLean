import EASD.StateSpace

open MeasureTheory SobolevSpace.Approximation Set Filter
open scoped ENNReal Topology

namespace EAS.MixedSobolev
noncomputable section

/-- A limit along all positive scales follows from every positive sequence of scales.
The finite prefix of an arbitrary sequence in the right-neighborhood filter is repaired. -/
theorem tendsto_positive_of_sequences {X : Type*} [TopologicalSpace X]
    (f : ℝ → X) (x : X)
    (hseq : ∀ ε : ℕ → ℝ, (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun i => f (ε i)) atTop (𝓝 x)) :
    Tendsto f (nhdsWithin 0 (Ioi 0)) (𝓝 x) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro ε hε
  let η : ℕ → ℝ := fun i => if 0 < ε i then ε i else 1
  have hηpos (i : ℕ) : 0 < η i := by
    dsimp [η]
    split_ifs with hi
    · exact hi
    · exact zero_lt_one
  have hηε : η =ᶠ[atTop] ε := by
    filter_upwards [hε.eventually self_mem_nhdsWithin] with i hi
    exact ite_eq_left hi
  have hη0 : Tendsto η atTop (𝓝 0) :=
    (hε.mono_right nhdsWithin_le_nhds).congr' hηε.symm
  apply (hseq η hηpos hη0).congr'
  filter_upwards [hηε] with i hi
  exact congrArg f hi

/-- Totalized scale map; on positive scales it is exactly the common density convolution. -/
def mollifyDensityReal {n m : ℕ} (μ : Mollifier n) (ε : ℝ)
    (U : DensitySpace n m) : DensitySpace n m :=
  if hε : 0 < ε then mollifyDensity μ hε U else U

/-- Strong density convergence as the real scale tends to zero from above. -/
theorem mollifyDensityReal_tendsto {n m : ℕ} (μ : Mollifier n) (U : DensitySpace n m) :
    Tendsto (fun ε => mollifyDensityReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  apply tendsto_positive_of_sequences
  intro ε hε hε0
  apply (mollifyDensity_tendsto μ U ε hε hε0).congr'
  exact Eventually.of_forall fun i => by simp [mollifyDensityReal, hε i]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Totalized scale map for the bounded homogeneous velocity graph. -/
def mollifyVelocityReal {n k : ℕ} (μ : Mollifier n) (ε : ℝ)
    (U : VelocitySpace n k F) : VelocitySpace n k F :=
  if hε : 0 < ε then mollifyVelocity μ hε U else U

/-- Strong homogeneous graph convergence along all positive real scales. -/
theorem mollifyVelocityReal_tendsto {n k : ℕ} (μ : Mollifier n) (U : VelocitySpace n k F)
    (u : Point n → F) (huU : (U.val.1 : Point n → F) =ᵐ[volume] u)
    (hu : UniformContinuous u) :
    Tendsto (fun ε => mollifyVelocityReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) := by
  apply tendsto_positive_of_sequences
  intro ε hε hε0
  apply (mollifyVelocity_tendsto μ U u huU hu ε hε hε0).congr'
  exact Eventually.of_forall fun i => by simp [mollifyVelocityReal, hε i]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- A single real scale for both components of the article's Banach state space. -/
def mollifyStateReal {n m : ℕ} (μ : Mollifier n) (ε : ℝ)
    (U : StateSpace n m) : StateSpace n m :=
  (mollifyDensityReal μ ε U.1, mollifyVelocityReal μ ε U.2)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
/-- The complete data approximation as ε→0+, in the spatial Banach norm. -/
theorem mollifyStateReal_tendsto {n m : ℕ} (μ : Mollifier n) (U : StateSpace n m)
    (u : Point n → Point n) (huU : (U.2.val.1 : Point n → Point n) =ᵐ[volume] u)
    (hu : UniformContinuous u) :
    Tendsto (fun ε => mollifyStateReal μ ε U) (nhdsWithin 0 (Ioi 0)) (𝓝 U) :=
  (mollifyDensityReal_tendsto μ U.1).prodMk_nhds
    (mollifyVelocityReal_tendsto μ U.2 u huU hu)

end
end EAS.MixedSobolev

#print axioms EAS.MixedSobolev.mollifyDensityReal_tendsto
#print axioms EAS.MixedSobolev.mollifyVelocityReal_tendsto
#print axioms EAS.MixedSobolev.mollifyStateReal_tendsto
