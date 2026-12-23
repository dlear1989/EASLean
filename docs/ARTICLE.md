# Reading the formalization alongside the article

The main comparison is with *Finite-Time Breakdown for the Multidimensional Euler–Alignment System with Weakly Singular Kernels*. Follow the linked declarations for the precise quantifiers. Throughout, the kernel exponent satisfies 0 < σ < n. The breakdown proof writes n = d + 1 and uses coordinate zero for the distinguished axis. The other coordinates are indexed by `Fin d`. Setting m = k + 1 turns the hypothesis n < 2k into m > n/2 + 1.

## A · Origin identities and Riccati inequality

[OriginPDEAssembly](../EAS/OriginPDEAssembly.lean) connects the equations to identities at the origin. [Riccati](../EAS/Riccati.lean) contains the longitudinal cancellation and the time bound. [OriginEndpoint](../Joint/OriginEndpoint.lean) handles derivatives within the closed time interval. The compact estimate enters the joint development through `compact_from_easlean` in [Joint436](../Joint/Joint436.lean).

## B · Reflections and transverse sign

The data satisfy invariance of density and equivariance of velocity under each coordinate reflection. For every transverse coordinate i the initial condition is xᵢuᵢ(x) ≥ 0. [HalfSpaceInfimum](../EAS/HalfSpaceInfimum.lean) treats the spatial infimum without assuming a minimizer. Follow [TrajectoryDuhamel](../EAS/TrajectoryDuhamel.lean), [TrajectoryWeight](../EAS/TrajectoryWeight.lean) and [HalfSpaceSignPropagation](../EAS/HalfSpaceSignPropagation.lean) for the characteristic estimate and sign argument.

## C · Flow and density

[ClassicalJacobian](../EAS/ClassicalJacobian.lean) supplies the flow construction. [FlowOntoHalfSpace](../EAS/FlowOntoHalfSpace.lean) and [FlowL1Transport](../EAS/FlowL1Transport.lean) connect it to the spatial estimates. The maximal-solution conservation statement is queried separately as `EAS.Mild.maximal_conservation` in [Full436](../Joint/Full436.lean).

## D · Local existence and continuation

[InteriorPath](../EASD/InteriorPath.lean) is the solution class on compact time intervals. The equations hold in the interior. [InteriorExtend](../EASD/InteriorExtend.lean) treats the endpoints. [Joint436](../Joint/Joint436.lean) states `interior_local_to_maximal` for nonnegative data encoded in `StateSpace`. Data are represented by Sobolev classes and spatial representatives. Applying the theorem to paper data requires identifying those representatives. The base velocity space controls bounded velocity and top derivatives without requiring finite kinetic L² norm of the velocity itself.

* **Frequency decomposition.** [GeneralSplit](../Joint/GeneralSplit.lean), [GeneralInteger](../Joint/GeneralInteger.lean), [GeneralReal](../Joint/GeneralReal.lean) and [GeneralVector](../Joint/GeneralVector.lean) cover general cutoffs, norm comparison, real weak gradients and vector assembly.
* **Alignment derivatives.** See [FirstBridge](../Joint/FirstBridge.lean), [FirstUniform](../Joint/FirstUniform.lean), [SecondAlignment](../Joint/SecondAlignment.lean) and [SecondTensor](../Joint/SecondTensor.lean).
* **Choice of velocity space.** For continuous density and continuous compactly supported velocity with nonzero momentum, the [momentum asymptotic](../Joint/TailMomentum.lean) gives [failure of L² integrability](../Joint/TailThreshold.lean) when 2σ ≤ n, including equality. [TailWitness](../Joint/TailWitness.lean) supplies examples. For 2σ > n and initial velocity in L², see [the convolution identity](../Joint/BaseKernelIdentity.lean), [transport](../Joint/BaseTransport.lean) and [propagation](../Joint/BaseLocal.lean). [BaseData](../Joint/BaseData.lean) includes the raw-data theorem and initial trace for the additional Hᵐ⁺¹ regularity. Its density representatives in Hᵐ and W¹,¹ must agree.

## E · Breakdown and Gaussian family

In [Joint436](../Joint/Joint436.lean), `pointwise_singularity` assumes `InitialFields`, the symmetries and sign in B, and strictly negative initial `compressionAt`. It gives a maximal lifespan L with 0 < L ≤ 1/(−compressionAt), a divergent time integral of the gradient supremum norm, the velocity maximum principle and arbitrarily large gradient norms near L.

[GaussianBridge](../Joint/GaussianBridge.lean) gives the general family. For all cⱼ > 0 and λ above the threshold, `gaussian_general_breakdown` yields L ≤ 1/(λ − threshold). Consult this declaration for the full parameter range.
