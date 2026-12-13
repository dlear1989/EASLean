import EAS.CoordinateDual
import EAS.MatrixLiouville

namespace EAS.FlowDerivativeMatrix

open scoped BigOperators

/-- Coordinate matrix of a genuine Euclidean continuous linear map. -/
noncomputable def matrix {d : ℕ} :
    (OriginSpace d →L[ℝ] OriginSpace d) →L[ℝ] Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ where
  toFun D := fun i j => D (EuclideanSpace.single j 1) i
  map_add' D E := by ext i j; rfl
  map_smul' c D := by ext i j; rfl
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ (OriginSpace d) (EuclideanSpace.single j 1)).continuous

@[simp] theorem matrix_apply {d : ℕ} (D : OriginSpace d →L[ℝ] OriginSpace d)
    (i j : Fin (d + 1)) : matrix D i j = D (EuclideanSpace.single j 1) i := rfl

@[simp] theorem matrix_id {d : ℕ} : matrix (ContinuousLinearMap.id ℝ (OriginSpace d)) = 1 := by
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

@[simp] theorem matrix_comp {d : ℕ} (D J : OriginSpace d →L[ℝ] OriginSpace d) :
    matrix (D.comp J) = matrix D * matrix J := by
  ext i j
  have hx : J (EuclideanSpace.single j 1) = ∑ k : Fin (d + 1),
      (J (EuclideanSpace.single j 1) k) • EuclideanSpace.single k (1 : ℝ) := by
    ext l
    simp [Pi.single_apply, mul_ite]
  change D (J (EuclideanSpace.single j 1)) i = _
  rw [hx]
  simp [map_sum, map_smul, Matrix.mul_apply, mul_comm]

/-- Differentiation commutes with the finite coordinate representation. -/
theorem hasDerivWithinAt {d : ℕ} {J : ℝ → (OriginSpace d →L[ℝ] OriginSpace d)}
    {D : OriginSpace d →L[ℝ] OriginSpace d} {s : Set ℝ} {t : ℝ}
    (hJ : HasDerivWithinAt J D s t) :
    HasDerivWithinAt (fun r => matrix (J r)) (matrix D) s t := by
  change HasDerivWithinAt (fun r i j => J r (EuclideanSpace.single j 1) i)
    (fun i j => D (EuclideanSpace.single j 1) i) s t
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hh := hJ.clm_apply (hasDerivAt_const t (EuclideanSpace.single j 1)).hasDerivWithinAt
  simp only [map_zero, add_zero] at hh
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hh

/-- The determinant differential equation applies to an actual covector
matrix obtained from an operator-valued variational solution. -/
theorem det_hasDerivAt {d : ℕ} {J : ℝ → (OriginSpace d →L[ℝ] OriginSpace d)}
    {D : OriginSpace d →L[ℝ] OriginSpace d} {t : ℝ}
    (hJ : HasDerivAt J (D.comp (J t)) t) :
    HasDerivAt (fun s => (matrix (J s)).det)
      ((matrix D).trace * (matrix (J t)).det) t := by
  have hm : HasDerivAt (fun s => matrix (J s)) (matrix (D.comp (J t))) t := by
    change HasDerivAt (fun s i j => J s (EuclideanSpace.single j 1) i)
      (fun i j => D (J t (EuclideanSpace.single j 1)) i) t
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hh := hJ.clm_apply (hasDerivAt_const t (EuclideanSpace.single j 1))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply] at hh
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hh
  rw [matrix_comp] at hm
  exact EAS.MatrixLiouville.det_hasDerivAt hm

end EAS.FlowDerivativeMatrix

#print axioms EAS.FlowDerivativeMatrix.matrix_comp
#print axioms EAS.FlowDerivativeMatrix.det_hasDerivAt
