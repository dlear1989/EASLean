import EAS.OriginIntegral

namespace EAS

/-- The second spatial Fréchet derivative, with its operator norm. -/
abbrev ClassicalHessian (d : ℕ) :=
  OriginSpace d →L[ℝ] (OriginSpace d →L[ℝ] OriginSpace d)

/-- Pin the metric of the nested operator space to the one induced by its
norm. This resolves the metric-instance ambiguity for bounded continuous
Hessian fields while retaining precisely the C_b norm. -/
abbrev BoundedClassicalHessian (d : ℕ) :=
  @BoundedContinuousFunction (OriginSpace d) (ClassicalHessian d) inferInstance
    (@NormedAddCommGroup.toSeminormedAddCommGroup (ClassicalHessian d) inferInstance).toPseudoMetricSpace

end EAS
