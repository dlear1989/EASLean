import EAS.BoundedClassicalFlow

namespace EAS.BoundedFlowStability

open Set Filter
open scoped NNReal Topology

/-- Forward stability of genuine characteristics on a compact interval. -/
theorem distance_forward {d : ℕ} {T : ℝ} {K : ℝ≥0}
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (f g : ℝ → OriginSpace d)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (u s (f s)) (Icc 0 T) s)
    (hgd : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (u s (g s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp ((K : ℝ) * t) := by
  have hright (q : ℝ → OriginSpace d)
      (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt q (u s (q s)) (Icc 0 T) s)
      (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt q (u s (q s)) (Ici s) s := by
    apply (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r hr hrt
    exact ⟨hs.1.trans hr, hrt.le⟩
  simpa only [sub_zero] using dist_le_of_trajectories_ODE_of_mem
    (s := fun _ => univ) (fun s hs => (hu s ⟨hs.1, hs.2.le⟩).lipschitzOnWith)
    hf (hright f hfd) (fun _ _ => mem_univ _) hg (hright g hgd)
    (fun _ _ => mem_univ _) (le_refl (dist (f 0) (g 0))) t ht

/-- Backward stability: distinct initial particles cannot meet. -/
theorem distance_backward {d : ℕ} {T : ℝ} {K : ℝ≥0}
    (u : ℝ → OriginSpace d → OriginSpace d)
    (hu : ∀ s ∈ Icc 0 T, LipschitzWith K (u s))
    (f g : ℝ → OriginSpace d)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (u s (f s)) (Icc 0 T) s)
    (hgd : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (u s (g s)) (Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (f 0) (g 0) ≤ dist (f t) (g t) * Real.exp ((K : ℝ) * t) := by
  let r : ℝ → ℝ := fun s => t - s
  let v : ℝ → OriginSpace d → OriginSpace d := fun s x => -u (r s) x
  have hm : MapsTo r (Icc 0 t) (Icc 0 T) := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
  have hv (s : ℝ) (hs : s ∈ Ico 0 t) : LipschitzOnWith K (v s) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simpa only [v, dist_neg_neg] using (hu (r s) (hm ⟨hs.1, hs.2.le⟩)).dist_le_mul x y
  have hd (q : ℝ → OriginSpace d)
      (hqd : ∀ s ∈ Icc 0 T, HasDerivWithinAt q (u s (q s)) (Icc 0 T) s)
      (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt (q ∘ r) (v s ((q ∘ r) s)) (Ici s) s := by
    have hl : HasDerivWithinAt q (u (r s) (q (r s))) (Iic (r s)) (r s) := by
      apply (hqd (r s) (hm ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
      have hp : 0 < r s := sub_pos.mpr hs.2
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with a ha hap
      exact ⟨hap.le, ha.trans (hm ⟨hs.1, hs.2.le⟩).2⟩
    have hr : HasDerivWithinAt r (-1) (Ici s) s :=
      by
        convert (hasDerivAt_id s).const_sub t |>.hasDerivWithinAt (s := Ici s) using 1
        ext a
        rfl
    have hmap : MapsTo r (Ici s) (Iic (r s)) := fun a ha => sub_le_sub_left ha t
    convert hl.scomp s hr hmap using 1 <;>
      simp only [v, Function.comp_def, neg_one_smul]
  have h := dist_le_of_trajectories_ODE_of_mem hv
    (hf.comp (continuous_const.sub continuous_id).continuousOn hm) (hd f hfd)
    (fun _ _ => mem_univ _)
    (hg.comp (continuous_const.sub continuous_id).continuousOn hm) (hd g hgd)
    (fun _ _ => mem_univ _) (le_refl (dist (f (r 0)) (g (r 0)))) t ⟨ht.1, le_rfl⟩
  simpa only [Function.comp_def, r, Pi.sub_apply, id_eq, sub_self, sub_zero] using h

end EAS.BoundedFlowStability

#print axioms EAS.BoundedFlowStability.distance_forward
#print axioms EAS.BoundedFlowStability.distance_backward
