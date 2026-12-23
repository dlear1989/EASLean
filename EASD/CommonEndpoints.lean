import EASD.CommonHessian
open PDE
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace EAS.MixedSobolev EAS.DataApproximation
open EAS.HomogeneousEmbedding EAS.HomogeneousInterpolation
local notation "Pt" => EAS.MixedSobolev.Point
open scoped Gradient Laplacian ENNReal Sobolev Topology
namespace EAS.UniformTime
noncomputable section
variable {n k : ℕ}

/-- Pass a time-integrated estimate from compact interior intervals
to the whole slab, including both endpoints. -/
theorem extend_integral {T : ℝ} {F G : ℝ → ℝ}
    (hf : ContinuousOn F (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T))
    (hi : ∀ a b, 0 < a → a ≤ b → b < T →
      F b ≤ F a + ∫ s in Icc a b, G s) :
    ∀ t ∈ Icc 0 T, F t ≤ F 0 + ∫ s in Icc 0 t, G s := by
  intro t ht
  have ht0 := ht.1
  rcases ht0.eq_or_lt with he|hpos
  · rw [← he,integral_Icc_eq_integral_Ioc,Ioc_self]
    simp
  have hT := hpos.trans_le ht.2
  let Z := fun s => ∫ r in (0:ℝ)..s, G r
  have hZ : ContinuousOn Z (Icc 0 T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn G (uIcc 0 T) volume by
        rw [uIcc_of_le hT.le]; exact hg.integrableOn_Icc)
    rw [uIcc_of_le hT.le] at hh
    exact hh
  have hb (b : ℝ) (hb : b ∈ Ioo 0 T) : F b ≤ F 0 + Z b := by
    have hz : (0 : ℝ) ∈ closure (Ioo 0 b) := by
      rw [closure_Ioo hb.1.ne]
      exact ⟨le_rfl,hb.1.le⟩
    have hsub : Ioo 0 b ⊆ Icc 0 T := fun _ h => ⟨h.1.le,(h.2.trans hb.2).le⟩
    have hh : F b ≤ F 0 + (Z b - Z 0) := by
      apply ContinuousWithinAt.closure_le (f := fun _ => F b)
        (g := fun a => F a + (Z b - Z a)) hz continuousWithinAt_const
        (((hf.add (continuousOn_const.sub hZ)) 0 ⟨le_rfl,hT.le⟩).mono hsub)
      intro a ha
      have h1 := (hg.mono (Icc_subset_Icc_right (ha.2.trans hb.2).le)).intervalIntegrable_of_Icc
        (μ := volume) ha.1.le
      have h2 := (hg.mono (Icc_subset_Icc ha.1.le hb.2.le)).intervalIntegrable_of_Icc
        (μ := volume) ha.2.le
      have he : Z b - Z a = ∫ s in Icc a b, G s := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha.2.le]
        unfold Z
        exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      rw [he]
      exact hi a b ha.1 ha.2.le hb.2
    simpa [Z] using hh
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0]
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  exact ContinuousWithinAt.closure_le (g := fun s => F 0 + Z s) hcl
    ((hf t ht).mono Ioo_subset_Icc_self)
    (((continuousOn_const.add hZ) t ht).mono Ioo_subset_Icc_self) hb

end
end EAS.UniformTime
#print axioms EAS.UniformTime.extend_integral
