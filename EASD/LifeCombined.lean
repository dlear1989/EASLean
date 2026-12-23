import EASD.LifeGronwall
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

def lowCoeff (σ N M m V K d : ℝ) :=
  (M*d + 2*(σ+1)*(M*N+m) + d*d*m) + (d+1+2*(σ+1)*N) +
    (2*(σ+1)*d+3*d*d) + 3 + d*K*V

def EulerPath.low (c : EulerPath σ Z T) (t : ℝ) := c.P t + c.H t + c.J t
def EulerPath.lowRate (c : EulerPath σ Z T) (M K t : ℝ) :=
  c.pRate M t + c.hRate M t + (n:ℝ)*c.jRate K t

theorem low_algebra {P H J G d M N m V K : ℝ}
    (hp : 0 ≤ P) (hh : 0 ≤ H) (hj : 0 ≤ J) (hg : 0 ≤ G)
    (hd : 0 ≤ d) (hs : 0 < σ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hv : 0 ≤ V) (hk : 0 ≤ K) :
    M*(d*H)+P*(d*G)+P*G +
      (2*(σ+1)*((P*N + d*J)*G + (M*N+m)*H) + 3*G*H) +
      d*(d*J*G + m*(d*H) + (2*(d*G)+K*V)*J) ≤
      lowCoeff σ N M m V K d*(1+G)*(P+H+J) := by
  let X := (1+G)*(P+H+J)
  have h1 : H ≤ X := by unfold X; nlinarith
  have h2 : G*P ≤ X := by unfold X; nlinarith
  have h3 : G*J ≤ X := by unfold X; nlinarith
  have h4 : G*H ≤ X := by unfold X; nlinarith
  have h5 : J ≤ X := by unfold X; nlinarith
  have ha := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ M*d + 2*(σ+1)*(M*N+m) + d*d*m)
  have hb := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d+1+2*(σ+1)*N)
  have hc := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*(σ+1)*d+3*d*d)
  have he := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 3)
  have hf := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ d*K*V)
  unfold lowCoeff
  rw [mul_assoc _ (1+G)]
  change _ ≤ _ * X
  linarith only [ha,hb,hc,he,hf]

end
end EAS.Mild
#print axioms EAS.Mild.low_algebra

