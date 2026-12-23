import EASD.HighPassDerivatives

open MeasureTheory FourierTransform SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal SchwartzMap Convolution Sobolev

namespace EAS.HomogeneousEmbedding
noncomputable section

/-- The uniform derivative estimate holds for the actual real Hk graph row,
by uniqueness of weak derivatives, rather than only for an abstract multiplier. -/
theorem real_highpass_graph_row_bound {n k : ℕ} (R : ℝ)
    (u : Lp ℝ ∞ (volume : Measure (Point n)))
    (g : Lp ℝ 2 (volume : Measure (Point n)))
    (h : Lp ℂ 2 (volume : Measure (Point n))) (H : W^{k,2}(ℝ^n))
    (hb : baseRepresentative H =ᵐ[volume] fun x => (h x).re)
    (hh : (h : 𝓢'(Point n, ℂ)) =
      𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun ξ => 1 - (scaledCutoff R ξ : ℂ))
        (𝓕 ((Complex.ofRealCLM.compLp u) : 𝓢'(Point n, ℂ)))))
    (α : List (Fin n)) (hα : α.length ≤ k)
    (hu : VectorValued.HasWeakDerivativeOn ⊤ α u g) :
    lpNorm (H.val (derivIndexOfList α hα) : Point n → ℝ) 2 volume ≤ ‖g‖ := by
  obtain ⟨w, hw, hwn⟩ := highpass_weak_derivative_bound R
    (Complex.ofRealCLM.compLp u) (Complex.ofRealCLM.compLp g) h α
    (mapped_weak_derivative Complex.ofRealCLM u g α hu) hh
  let v : Lp ℝ 2 (volume : Measure (Point n)) := Complex.reCLM.compLp w
  have hv : (v : Point n → ℝ) =ᵐ[volume] fun x => (w x).re :=
    Complex.reCLM.coeFn_compLp w
  have hweak : HasWeakDerivativeOn Set.univ α (baseRepresentative H) v := by
    apply hw.1.congr_ae
    · simpa only [domainMeasure, Measure.restrict_univ] using hb.symm
    · simpa only [domainMeasure, Measure.restrict_univ] using hv.symm
  have hrow := H.property.hasWeakDerivativeOn_list α hα
  have he : (H.val (derivIndexOfList α hα) : Point n → ℝ) =ᵐ[volume] v := by
    simpa only [domainMeasure, Measure.restrict_univ] using
      hrow.unique_ae isOpen_univ hweak
  have hn : lpNorm (H.val (derivIndexOfList α hα) : Point n → ℝ) 2 volume = ‖v‖ := by
    change (eLpNorm _ _ volume).toReal = _
    rw [eLpNorm_congr_ae he]
    rfl
  rw [hn]
  calc
    ‖v‖ ≤ ‖w‖ := by simpa using Complex.reCLM.norm_compLp_le w
    _ ≤ ‖Complex.ofRealCLM.compLp g‖ := hwn
    _ ≤ ‖g‖ := by simpa using Complex.ofRealCLM.norm_compLp_le g

/-- Globally controlled Hk approximants of the original homogeneous graph.
The base bound has a universal kernel constant; every top-order derivative
is controlled by the corresponding original derivative, uniformly in R. -/
theorem controlled_highpass_graphs {n k : ℕ} [NeZero n] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : EAS.MixedSobolev.VelocitySpace n k ℝ)
      (R : ℝ), 1 ≤ R → ∃ H : W^{k,2}(ℝ^n),
      (U.val.1 : Point n → ℝ) =ᵐ[volume] (fun x =>
        ((EAS.HomogeneousInterpolation.lowPassKernel
          ((𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM) R)
            ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U.val.1) x + baseRepresentative H x) ∧
      (∀ᵐ x ∂volume, ‖baseRepresentative H x‖ ≤ C * ‖U.val.1‖) ∧
      (∀ a : Fin k → Fin n,
        lpNorm (H.val (derivIndexOfList (List.ofFn a) (by simp)) : Point n → ℝ)
          2 volume ≤ ‖U.val.2 a‖) := by
  let K : 𝓢(Point n, ℝ) :=
    (𝓕⁻ cutoffSchwartz : 𝓢(Point n, ℂ)).postcompCLM Complex.reCLM
  let C : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℝ‖ * lpNorm K 1 volume
  refine ⟨C, le_add_of_nonneg_right (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (ContinuousLinearMap.mul ℝ ℝ)) lpNorm_nonneg), fun U R hR => ?_⟩
  have hv (j : Fin n) : VectorValued.HasWeakDerivativeOn ⊤
      (List.replicate k j) U.val.1 (U.val.2 (fun _ => j)) := by
    simpa only [List.ofFn_const] using
      (EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property (fun _ => j)
  let uc := Complex.ofRealCLM.compLp U.val.1
  obtain ⟨h, hh, hid, hsplit⟩ := scaled_complex_frequency_split hR uc
    (fun j => Complex.ofRealCLM.compLp (U.val.2 (fun _ => j)))
    (fun j => mapped_weak_derivative Complex.ofRealCLM _ _ _ (hv j))
  obtain ⟨H, hH⟩ := Fractional.exists_wkpSpaceOn_re_of_memSobolev h hh
  have he := EAS.HomogeneousInterpolation.scaled_low_convolution_real cutoffSchwartz U.val.1
    (zero_lt_one.trans_le hR)
  have hreal : (U.val.1 : Point n → ℝ) =ᵐ[volume] fun x =>
      ((EAS.HomogeneousInterpolation.lowPassKernel K R)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U.val.1) x + baseRepresentative H x := by
    filter_upwards [hsplit, Complex.ofRealCLM.coeFn_compLp U.val.1, hH] with x hx hux hHx
    change baseRepresentative H x = (h x).re at hHx
    have hre := congrArg Complex.re (hux.symm.trans hx)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.add_re, ← hHx] at hre
    rw [← congrFun he x]
    exact hre
  refine ⟨H, hreal, ?_, ?_⟩
  · filter_upwards [hreal, EAS.MixedSobolev.base_ae_bound U.val.1] with x hx hux
    have hlow := EAS.HomogeneousInterpolation.lowPass_convolution_derivative_bound
      K U.val.1 (zero_lt_one.trans_le hR) [] x
    simp only [PDE.iteratedPartialDeriv, List.length_nil, pow_zero, one_mul] at hlow
    have hbase : baseRepresentative H x = U.val.1 x -
        ((EAS.HomogeneousInterpolation.lowPassKernel K R)
          ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U.val.1) x := by linarith
    rw [hbase]
    calc
      _ ≤ ‖U.val.1 x‖ + ‖((EAS.HomogeneousInterpolation.lowPassKernel K R)
          ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] U.val.1) x‖ := norm_sub_le _ _
      _ ≤ ‖U.val.1‖ + ‖ContinuousLinearMap.mul ℝ ℝ‖ * lpNorm K 1 volume * ‖U.val.1‖ :=
        add_le_add hux hlow
      _ = C * ‖U.val.1‖ := by dsimp [C]; ring
  · intro a
    exact real_highpass_graph_row_bound R U.val.1 (U.val.2 a) h H hH hid
      (List.ofFn a) (by simp)
      ((EAS.MixedSobolev.mem_graph_iff_weak U.val).mp U.property a)

end
end EAS.HomogeneousEmbedding

#print axioms EAS.HomogeneousEmbedding.real_highpass_graph_row_bound

#print axioms EAS.HomogeneousEmbedding.controlled_highpass_graphs
