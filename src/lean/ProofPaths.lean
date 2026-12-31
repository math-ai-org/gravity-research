import Gravity
import Lean

/- Regression check for the proof terms of the realization.
Walk project declarations, including private helper declarations. A dependency
does not establish that every hypothesis of the caller has been discharged. -/
open Lean

private partial def dependencies (env : Environment) (n : Name) (seen : NameSet) :
    NameSet := Id.run do
  if seen.contains n || !((`Gravity).isPrefixOf n || n.toString.startsWith "_private.Gravity") then
    return seen
  let some ci := env.find? n | return seen
  let some v := ci.value? (allowOpaque := true) | return seen.insert n
  return v.getUsedConstants.foldl (fun a b => dependencies env b a) (seen.insert n)

run_cmd do
  let env ← getEnv
  let boost := [``Gravity.CanonicalExchange.ScalarPair.transverse, ``Gravity.CanonicalExchange.ScalarPair.longitudinal,
    ``Gravity.CanonicalExchange.ScalarPair.recover]
  let flow := [``Gravity.SpinExtension.unique, ``Gravity.SpinExtension.lift,
    ``Gravity.SpinExtension.inverse]
  let limit := [``Gravity.SpinLimit.initial, ``Gravity.SpinLimit.phase,
    ``Gravity.SpinLimit.insertion, ``Gravity.SpinLimit.derivative,
    ``Gravity.SpinLimit.propagate, ``Gravity.SpinLimit.decode]
  let copy := [``Gravity.SpinRows.orthogonal, ``Gravity.SpinRows.averageLaw,
    ``Gravity.SpinLimit.initial, ``Gravity.SpinWave.driftMode, ``Gravity.SpinFourier.invert,
    ``Gravity.SpinFourier.hermitian, ``Gravity.SpinFourier.derivativeIntegral,
    ``Gravity.SpinFourier.readout, ``Gravity.SpinDynamics.comparison,
    ``Gravity.SpinCopy.projectedEstimate]
  let some info := env.find? ``Gravity.EinsteinLimit.conditional
    | throwError "Missing conditional theorem."
  -- Check the public hypotheses, separately from dependencies of the proof.
  -- This is a syntactic guard. It cannot detect equivalent reformulations.
  let forbidden := [``Gravity.GaugeVariation.EinsteinScalar, ``Gravity.HarmonicFlow.Reduced,
      ``Gravity.Realization.Stationary, ``Gravity.GaugeVariation.metric,
      ``Gravity.GaugeVariation.residual, ``Gravity.SpinLimit.Drift, ``Gravity.SpinLimit.Read]
  let some result := env.find? ``Gravity.EinsteinLimit.Limit
    | throwError "Missing limit statement."
  unless info.type.getUsedConstants.contains ``Gravity.EinsteinLimit.Limit do
    throwError "The conditional theorem no longer concludes the joint limit."
  let some statement := result.value? (allowOpaque := true)
    | throwError "Cannot inspect limit statement."
  for dep in [``Gravity.GaugeVariation.EinsteinScalar, ``Gravity.SpinDecode.decode,
      ``Gravity.ScalarReadout.Matches, ``Gravity.SpinContinuum.discrepancy] do
    unless statement.getUsedConstants.contains dep do
      throwError "Missing conclusion {dep} from the joint limit"
  for dep in forbidden ++ [``Gravity.SpinRealization.Trajectory] do
    let input := info.type.find? fun e =>
      match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false
    if input.isSome then
      throwError "Unexpected input {dep} to the conditional theorem"
  -- Inspect the constructor domains as well as the theorem's public type.
  -- In particular the variation and spatial-estimate inputs must not wrap
  -- a field equation, stationarity or a measurement conclusion.
  let linearization := [``Gravity.TorusFrozen.Linearization.mk,
    ``Gravity.TorusLinear.HessianForm, ``Gravity.TorusLinear.Gradients]
  let inputs := linearization ++ [``Gravity.LegendreFlow.Model.mk, ``Gravity.LegendreFlow.Regular.mk,
    ``Gravity.Realization.Scheme.mk, ``Gravity.SpinChart.Chart.mk,
    ``Gravity.SpinRealization.Trajectory, ``Gravity.SpatialEnergy.Slice.mk,
    ``Gravity.SpatialEnergy.Witness.ambient, ``Gravity.SpatialEnergy.Principal.mk,
    ``Gravity.SpatialEnergy.Kernel.mk, ``Gravity.Continuation.Local.mk,
    ``Gravity.Continuation.Estimate, ``Gravity.LocalVariation.Input.mk,
    ``Gravity.LocalVariation.Coefficients.mk, ``Gravity.TimeTest.Balance.mk,
    ``Gravity.NormalVariation.Curve.mk, ``Gravity.ClockVariation.Background.mk,
    ``Gravity.GaugeVariation.Geometry.mk, ``Gravity.GaugeVariation.Direction.mk,
    ``Gravity.GaugeVariation.Reduction.mk, ``Gravity.GaugeVariation.Initial,
    ``Gravity.HarmonicInitial.Slice.mk, ``Gravity.HarmonicInitial.Data.mk,
    ``Gravity.HarmonicFlow.System.mk, ``Gravity.ScalarReadout.Coupling,
    ``Gravity.ScalarReadout.Probes.mk, ``Gravity.BoundaryFlux.Current.mk,
    ``Gravity.BoundaryFlux.Variation.mk, ``Gravity.ScalarAction.Sector.mk,
    ``Gravity.TorusLegendre.Coefficients.mk, ``Gravity.TorusLegendre.admissible,
    ``Gravity.TorusScheme.Stability, ``Gravity.TorusStability.Point.mk, ``Gravity.TorusStability.Tests,
    ``Gravity.TorusRealization.Reference.mk, ``Gravity.TorusRealization.LocalBounds,
    ``Gravity.TorusKernel.Lipschitz, ``Gravity.TorusWave.Regular.mk, ``Gravity.TorusJacobian.Data.mk,
    ``Gravity.TorusStability.Estimates.mk, ``Gravity.TorusRealization.CoefficientBounds,
    ``Gravity.TorusDensity.Representation.mk, ``Gravity.TorusDensity.Atlas.mk, ``Gravity.TorusFrame.Frame.mk]
  for name in inputs do
    let some decl := env.find? name | throwError "Missing input {name}"
    let used := decl.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in forbidden ++ [``Gravity.ScalarReadout.Matches, ``Gravity.PulseLimit.Tests] do
      if used.contains dep then
        throwError "Unexpected dependency {dep} in {name}"
  logInfo m!"Inspected {inputs.length} input declarations for prohibited dependencies."
  for root in [``Gravity.SpinExistence.realization, ``Gravity.SpinStandard.realization,
      ``Gravity.SpinContinuum.iterated, ``Gravity.SpinPulse.central,
      ``Gravity.EinsteinLimit.conditional, ``Gravity.TorusLimit.conditional,
      ``Gravity.TorusRealization.realization, ``Gravity.TorusFrozen.realization] do
    let realized := dependencies env root {}
    for dep in [``Gravity.SpinLimit.Drift, ``Gravity.SpinLimit.Read, ``Gravity.SpinLimit.observable] do
      if realized.contains dep then
        throwError "{root} imports a conditional representation via {dep}"
  let joint := [``Gravity.SpinMoments.centeredNorm, ``Gravity.SpinMoments.product,
    ``Gravity.SpinMoments.phase, ``Gravity.SpinMoments.read, ``Gravity.SpinMoments.insertion,
    ``Gravity.SpinWave.driftOfInsertion, ``Gravity.SpinFourier.driftBound,
    ``Gravity.SpinMoments.drift, ``Gravity.SpinMoments.comparison, ``Gravity.SpinJoint.bound,
    ``Gravity.SpinJoint.copies, ``Gravity.SpinJoint.weighted]
  let sector := [``Gravity.ScalarAction.split, ``Gravity.ScalarAction.critical,
    ``Gravity.ScalarAction.criticalValue, ``Gravity.ScalarAction.integralQuadratic,
    ``Gravity.ScalarAction.quadraticAction, ``Gravity.ScalarAction.translate,
    ``Gravity.ScalarAction.actionChange, ``Gravity.ScalarAction.energyChange,
    ``Gravity.ScalarAction.central, ``Gravity.ScalarExperiment.small, ``Gravity.ScalarResponse.recover]
  for (root, banned) in [(``Gravity.ScalarExperiment.construct, [``Gravity.ScalarReadout.Coupling,
      ``Gravity.ScalarReadout.identify, ``Gravity.ScalarReadout.response]),
      (``Gravity.ScalarAction.Sector.mk, [``Gravity.ScalarReadout.Coupling, ``Gravity.ScalarResponse.form,
        ``Gravity.LegendreFlow.energy, ``Gravity.PulseLimit.difference]),
      (``Gravity.HarmonicInitial.Data.mk, [``Gravity.GaugeVariation.Initial,
        ``Gravity.GaugeVariation.EinsteinScalar, ``Gravity.HarmonicFlow.Reduced]),
      (``Gravity.BoundaryFlux.Variation.mk, [``Gravity.TimeTest.Balance])] do
    let some decl := env.find? root | throwError "Missing {root}"
    let used := decl.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env root {})
    for dep in banned do
      if used.contains dep then throwError "Unexpected use of {dep} in {root}"
  for name in linearization ++ [``Gravity.TorusRealization.Reference.mk, ``Gravity.TorusRealization.LocalBounds,
      ``Gravity.TorusRealization.CoefficientBounds, ``Gravity.TorusDensity.Atlas.mk,
      ``Gravity.TorusDensity.Representation.mk] do
    let some decl := env.find? name | throwError "Missing {name}"
    let used := decl.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in [``Gravity.TorusRealization.Spectral, ``Gravity.TorusLimit.Joint,
        ``Gravity.TorusOrders.Rapid, ``Gravity.TorusOrders.All, ``Gravity.TorusMeasurement.Logical,
        ``Gravity.TorusScheme.Stability, ``Gravity.TorusStability.Tests,
        ``Gravity.Continuation.Local, ``Gravity.SpinRealization.Trajectory,
        ``Gravity.EinsteinLimit.Limit, ``Gravity.HarmonicFlow.System] do
      if used.contains dep then throwError "Unexpected use of {dep} in {name}"
  let finiteTests := [``Gravity.TorusRealization.CoefficientBounds, ``Gravity.TorusRealization.LocalBounds,
    ``Gravity.TorusStability.Estimates, ``Gravity.TorusStability.Point, ``Gravity.TorusStability.Tests,
    ``Gravity.TorusScheme.Stability, ``Gravity.Continuation.Local, ``Gravity.Continuation.Estimate]
  for name in linearization do
    let some decl := env.find? name | throwError "Missing {name}"
    let used := decl.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in finiteTests ++ [``Gravity.TorusModes.filter, ``Gravity.TorusStability.rhs,
        ``Gravity.TorusEmbedding.project, ``Gravity.TorusTaylor.width] do
      if used.contains dep then throwError "Finite input {dep} in continuum hypothesis {name}"
  let some frozen := env.find? ``Gravity.TorusFrozen.realization | throwError "Missing frozen theorem"
  for dep in [``Gravity.TorusFrozen.Linearization, ``Gravity.EinsteinLimit.Limit,
      ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All, ``Gravity.ScalarExperiment.Recovery] do
    unless frozen.type.getUsedConstants.contains dep do throwError "Missing {dep} from {frozen.name}"
  for dep in forbidden ++ finiteTests ++ [``Gravity.SpinRealization.Trajectory,
      ``Gravity.EinsteinLimit.Limit, ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All] do
    let input := frozen.type.find? fun e =>
      match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false
    if input.isSome then throwError "Unexpected input {dep} to {frozen.name}"
  let physical := dependencies env ``Gravity.TorusDensity.hamiltonianAt {}
  for dep in [``Gravity.TorusCoordinates.metric, ``Gravity.TorusGradient.gradient,
      ``Gravity.HarmonicDensity.offset, ``Gravity.HarmonicDensity.density,
      ``Gravity.HarmonicSymbol.velocity, ``Gravity.TorusFrame.cotangent,
      ``Gravity.TorusParseval.realField] do
    unless physical.contains dep do throwError "Missing {dep} in the physical Hamiltonian"
  for dep in forbidden ++ [``Gravity.LegendreFlow.energy, ``Gravity.TorusLegendre.velocity,
      ``Gravity.TorusLegendre.Coefficients.kinetic, ``Gravity.TorusLegendre.Coefficients.mixed,
      ``Gravity.TorusLegendre.Coefficients.static, ``Gravity.TorusDensity.Atlas.read,
      ``Gravity.SpinRealization.Trajectory] do
    if physical.contains dep then throwError "Unexpected input {dep} to the physical Hamiltonian"
  let synthesis := copy ++ joint ++ sector ++ [``Gravity.SpinJoint.diagonal,
    ``Gravity.SpinJoint.reconstruct, ``Gravity.ScalarExperiment.construct,
    ``Gravity.BoundaryFlux.integrate, ``Gravity.BoundaryFlux.divergence,
    ``Gravity.BoundaryFlux.timeDerivative, ``Gravity.BoundaryFlux.space,
    ``Gravity.BoundaryFlux.direction, ``Gravity.BoundaryFlux.zero] ++ [``Gravity.SpinSymbol.symbol, ``Gravity.SpinChart.canonical,
    ``Gravity.SpinContinuum.iterated, ``Gravity.SpatialEnergy.uniformWitness,
    ``Gravity.Continuation.family, ``Gravity.Continuation.construct,
    ``Gravity.Continuation.nonsingular, ``Gravity.Continuation.stay,
    ``Gravity.Continuation.continueOn, ``Gravity.SpinExistence.localTime,
    ``Gravity.SpinExistence.extend,
    ``Gravity.HamiltonLimit.hamilton, ``Gravity.LegendreFlow.derivative,
    ``Gravity.LegendreFlow.euler, ``Gravity.LegendreFlow.action,
    ``Gravity.SpinRealization.forSymbol, ``Gravity.SpinDecode.observables,
    ``Gravity.SpinDecode.coordinate, ``Gravity.SpinDecode.reconstruct,
    ``Gravity.Realization.variational, ``Gravity.TimeTest.balance, ``Gravity.TimeTest.localize,
    ``Gravity.LocalVariation.scalarParts, ``Gravity.ScalarVariation.first,
    ``Gravity.LocalVariation.metricParts, ``Gravity.LocalVariation.pairing,
    ``Gravity.LocalVariation.first, ``Gravity.LocalVariation.equations,
    ``Gravity.NormalVariation.jacobi, ``Gravity.NormalVariation.detDerivative,
    ``Gravity.NormalVariation.contracted, ``Gravity.NormalVariation.palatini,
    ``Gravity.NormalVariation.derivative, ``Gravity.ClockVariation.parts,
    ``Gravity.ClockVariation.normDerivative, ``Gravity.LocalVariation.scalarDerivative,
    ``Gravity.PulseLimit.tests, ``Gravity.SpinPulse.displaced, ``Gravity.SpinPulse.step,
    ``Gravity.ScalarReadout.identify, ``Gravity.ScalarReadout.cancel,
    ``Gravity.ScalarResponse.recover, ``Gravity.ScalarResponse.gradients,
    ``Gravity.ScalarLocalization.carrier, ``Gravity.ScalarLocalization.shift,
    ``Gravity.ScalarLocalization.spatial, ``Gravity.ScalarProbe.reconstruct,
    ``Gravity.GaugeVariation.endpoints, ``Gravity.GaugeVariation.localized,
    ``Gravity.GaugeVariation.differentiated, ``Gravity.HarmonicFlow.constrained,
    ``Gravity.HarmonicJets.bianchi, ``Gravity.HarmonicJets.stressDivergence,
    ``Gravity.HarmonicFlow.uniqueness]
  let torus := [``Gravity.TorusModes.separates, ``Gravity.TorusModes.approx,
    ``Gravity.TorusModes.filterOp, ``Gravity.TorusModes.pass, ``Gravity.TorusModes.converges,
    ``Gravity.TorusEmbedding.pairExt, ``Gravity.TorusEmbedding.form, ``Gravity.TorusEmbedding.seed,
    ``Gravity.TorusEmbedding.normEmbed, ``Gravity.TorusEmbedding.partialSum,
    ``Gravity.TorusScheme.compact, ``Gravity.TorusScheme.regular, ``Gravity.TorusScheme.smooth,
    ``Gravity.TorusScheme.uniform, ``Gravity.TorusScheme.tube, ``Gravity.TorusScheme.localData,
    ``Gravity.TorusLegendre.solve, ``Gravity.TorusLegendre.momentum, ``Gravity.TorusLegendre.smoothVelocity,
    ``Gravity.TorusLegendre.regular, ``Gravity.TorusLegendre.smoothEnergy,
    ``Gravity.TorusDecode.joint, ``Gravity.TorusDecode.compare, ``Gravity.TorusDecode.sobolevNorm,
    ``Gravity.SpinJoint.modes, ``Gravity.EinsteinLimit.conditional]
  let spatial := [``Gravity.TorusStability.stability, ``Gravity.TorusStability.decompose,
    ``Gravity.TorusStability.initial, ``Gravity.TorusGraph.pullDerivative, ``Gravity.TorusGraph.pullPair,
    ``Gravity.TorusGraph.exactOnBand, ``Gravity.TorusGraph.ibp, ``Gravity.TorusGraph.bound,
    ``Gravity.TorusGraph.iso, ``Gravity.TorusGradient.graphPair, ``Gravity.TorusGradient.gradientBound,
    ``Gravity.TorusGradient.byParts, ``Gravity.TorusGradient.commutes, ``Gravity.TorusEquation.evolution,
    ``Gravity.TorusEquation.coefficients, ``Gravity.TorusEquation.weak, ``Gravity.TorusTail.projection,
    ``Gravity.TorusTail.multiplierTail, ``Gravity.TorusTail.small, ``Gravity.SpatialEnergy.principalRate]
  let kernel := [``Gravity.TorusKernel.filterCommutator, ``Gravity.TorusKernel.derivativeCommutator,
    ``Gravity.TorusKernel.commutator, ``Gravity.TorusKernel.filterIntegral,
    ``Gravity.TorusKernel.derivativeIntegral, ``Gravity.TorusKernel.finite,
    ``Gravity.TorusKernel.realTransform, ``Gravity.TorusKernel.inversion,
    ``Gravity.TorusKernel.component, ``Gravity.TorusKernel.finiteVector,
    ``Gravity.TorusTranslation.iso, ``Gravity.TorusTranslation.cont,
    ``Gravity.TorusTranslation.pairNorm, ``Gravity.TorusTranslation.contRotate]
  let consistency := [``Gravity.TorusConsistency.consistency, ``Gravity.TorusConsistency.compare,
    ``Gravity.TorusConsistency.dual, ``Gravity.TorusConsistency.embedBound,
    ``Gravity.TorusConsistency.factorCost, ``Gravity.TorusConsistency.gradientBound,
    ``Gravity.TorusEquation.adjoint, ``Gravity.TorusEmbedding.absorption,
    ``Gravity.TorusRealization.prepare, ``Gravity.TorusRealization.allOrders]
  let wave := [``Gravity.TorusWave.positive, ``Gravity.TorusWave.blockLower, ``Gravity.TorusWave.blockSym,
    ``Gravity.TorusWave.principalSym, ``Gravity.TorusWave.normalSym, ``Gravity.TorusWave.shiftSym,
    ``Gravity.TorusWave.flux, ``Gravity.TorusRealization.symmetrize, ``Gravity.TorusJacobian.jacobian,
    ``Gravity.TorusJacobian.law, ``Gravity.TorusJacobian.left, ``Gravity.TorusJacobian.right]
  let density := [``Gravity.TorusRealization.identify, ``Gravity.TorusDensity.momentumRead,
    ``Gravity.TorusDensity.detVolume, ``Gravity.TorusCoordinates.determinant,
    ``Gravity.TorusCoordinates.frame, ``Gravity.TorusCoordinates.inverse,
    ``Gravity.TorusCoordinates.raw, ``Gravity.TorusCoordinates.pack,
    ``Gravity.TorusCoordinates.left, ``Gravity.TorusCoordinates.symmetric,
    ``Gravity.TorusParseval.parseval, ``Gravity.TorusParseval.component,
    ``Gravity.TorusParseval.expansion, ``Gravity.TorusParseval.conjugate, ``Gravity.TorusParseval.synth,
    ``Gravity.TorusFrame.dual, ``Gravity.TorusFrame.pair, ``Gravity.TorusFrame.cotangentAdd,
    ``Gravity.TorusFrame.readAdd, ``Gravity.TorusDensity.parseval,
    ``Gravity.TorusDensity.regular, ``Gravity.TorusDensity.symmetric,
    ``Gravity.TorusDensity.inverse, ``Gravity.TorusDensity.solve, ``Gravity.TorusDensity.injective,
    ``Gravity.TorusDensity.eventuallyInside, ``Gravity.TorusDensity.physical, ``Gravity.TorusDensity.integral,
    ``Gravity.TorusDensity.polynomial, ``Gravity.HarmonicDensity.offShell, ``Gravity.HarmonicDensity.duality,
    ``Gravity.HarmonicDensity.split, ``Gravity.HarmonicDensity.evaluate, ``Gravity.HarmonicSymbol.principal,
    ``Gravity.HarmonicDensity.allVelocities, ``Gravity.HarmonicSymbol.inverse]
  let measurement := [``Gravity.TorusMeasurement.dimension, ``Gravity.TorusMeasurement.traceBound,
    ``Gravity.SpinMeasurement.apparatus, ``Gravity.SpinMeasurement.estimate,
    ``Gravity.SpinMeasurement.construct, ``Gravity.SpinMeasurement.negativeAdjoint,
    ``Gravity.SpinMeasurement.adjoint, ``Gravity.SpinRotation.deviation, ``Gravity.SpinRotation.duhamel,
    ``Gravity.SpinRotation.planeAction, ``Gravity.SpinRotation.onProduct,
    ``Gravity.SpinSymmetry.evolved, ``Gravity.SpinSymmetry.quantized, ``Gravity.SpinSymmetry.empirical,
    ``Gravity.SpinSymmetry.preparation, ``Gravity.SpinSymmetry.capacity, ``Gravity.SpinSymmetry.dimension,
    ``Gravity.SpinSymmetry.triple, ``Gravity.SpinLogical.reduced, ``Gravity.SpinLogical.traceLift,
    ``Gravity.SpinLogical.factor, ``Gravity.SpinLogical.implement, ``Gravity.SpinCopy.projectedEstimate]
  let common := [``Gravity.HarmonicInitial.initial, ``Gravity.HarmonicInitial.trialZero, ``Gravity.HarmonicInitial.affine,
          ``Gravity.HarmonicInitial.harmonic, ``Gravity.HarmonicInitial.derivative, ``Gravity.HarmonicInitial.unique,
          ``Gravity.TorusMeasurement.logical, ``Gravity.TorusOrders.joint, ``Gravity.TorusOrders.uniform,
          ``Gravity.TorusOrders.changeOrder, ``Gravity.TorusOrders.loss, ``Gravity.TorusOrders.supported,
          ``Gravity.TorusOrders.lowerEmbed, ``Gravity.TorusOrders.cost, ``Gravity.TorusOrders.upper] ++ measurement ++ wave ++ density ++
    consistency ++ kernel ++ spatial ++ torus ++ synthesis
  let replaced := [``Gravity.TorusRealization.symmetrize, ``Gravity.TorusRealization.prepare,
    ``Gravity.TorusRealization.allOrders, ``Gravity.TorusStability.stability, ``Gravity.TorusStability.decompose,
    ``Gravity.TorusScheme.localData, ``Gravity.EinsteinLimit.conditional, ``Gravity.Continuation.family]
  let reference := [``Gravity.TorusFrozen.trajectories, ``Gravity.TorusFrozen.rates,
    ``Gravity.TorusFrozen.localEstimate, ``Gravity.TorusFrozen.projectionNear, ``Gravity.TorusFrozen.propagate,
    ``Gravity.TorusFrozen.control, ``Gravity.TorusLinear.nonlinear, ``Gravity.TorusLinear.compare,
    ``Gravity.TorusLinear.represent, ``Gravity.TorusLinear.gradients, ``Gravity.TorusTaylor.uniform,
    ``Gravity.TorusTaylor.neighbourhood, ``Gravity.TorusTaylor.remainder, ``Gravity.TorusTaylor.dominated,
    ``Gravity.TorusTaylor.absorb, ``Gravity.TorusStability.decomposeAt,
    ``Gravity.Continuation.familyWithRadii, ``Gravity.EinsteinLimit.ofTrajectories]
  let proof := dependencies env frozen.name {}
  for dep in replaced do
    if proof.contains dep then throwError "Unexpected use of {dep} in {frozen.name}"
  for (root, expected) in [(``Gravity.TorusRealization.realization, common),
      (``Gravity.TorusFrozen.realization, reference ++ common.filter (fun n => !replaced.contains n)),
      (``Gravity.TorusMeasurement.logical, measurement),
      (``Gravity.TorusStability.realization, spatial ++ torus ++ synthesis),
      (``Gravity.TorusLimit.conditional, torus ++ synthesis),
      (``Gravity.HarmonicDensity.read, [``Gravity.HarmonicDensity.duality, ``Gravity.HarmonicDensity.derivative,
        ``Gravity.HarmonicSymbol.derivative, ``Gravity.HarmonicDensity.split]),
      (``Gravity.EinsteinLimit.conditional, synthesis),
      (``Gravity.SpinJoint.modes, joint ++ [``Gravity.SpinJoint.sumBound]),
      (``Gravity.ScalarExperiment.construct, sector),
      (``Gravity.HarmonicSymbol.derivative, [``Gravity.HarmonicSymbol.principal,
        ``Gravity.HarmonicSymbol.gaugeLaw, ``Gravity.HarmonicSymbol.connectionLaw,
        ``Gravity.HarmonicSymbol.pairing]),
      (``Gravity.HarmonicSymbol.inverse, [``Gravity.HarmonicSymbol.involution]),
      (``Gravity.CanonicalExchange.ScalarPair.displacement, boost),
      (``Gravity.CanonicalExchange.ScalarPair.invariant, boost),
      (``Gravity.Fisher.weightedLimit, [``Gravity.Fisher.fisherLoss]),
      (``Gravity.Composition.phaseCalibration, [``Gravity.Composition.phaseDifference, ``Gravity.Composition.contrastValue]),
      (``Gravity.Composition.hiddenPhase, [``Gravity.Composition.contrastValue]),
      (``Gravity.Composition.vacuumTrace, [``Gravity.Composition.vacuumRoots]),
      (``Gravity.Probes.differentRays, [``Gravity.Probes.latitudeOverlap, ``Gravity.Probes.latitudeSeparation]),
      (``Gravity.Composition.trainId, [``Gravity.Composition.historyId]),
      (``Gravity.Composition.nullPair, [``Gravity.Composition.axial]),
      (``Gravity.Composition.commonCone, [``Gravity.primitive]),
      (``Gravity.Probes.nullIncrement, [``Gravity.Probes.boost]),
      (``Gravity.Probes.rankGrowth, [``Gravity.Probes.ricciMinor]),
      (``Gravity.Probes.twoFrequencies, [``Gravity.Probes.variance]),
      (``Gravity.Transport.originExists, [``Gravity.Transport.originLaw, ``Gravity.Transport.recenter]),
      (``Gravity.Transport.affineKernel, [``Gravity.Transport.cyclic]),
      (``Gravity.Transport.record, [``Gravity.Transport.marked]),
      (``Gravity.SpinExtension.hamiltonian, flow),
      (``Gravity.SpinLimit.observable, limit),
      (``Gravity.SpinExistence.realization, copy ++ [``Gravity.SpinExistence.existsRow,
        ``Gravity.SpinExistence.unique, ``Gravity.SpinCopy.ehrenfest]),
      (``Gravity.SpinStandard.realization, copy ++ [``Gravity.SpinStandard.regular,
        ``Gravity.SpinChart.canonical, ``Gravity.SpinChart.testDerivative,
        ``Gravity.SpinSymbol.column, ``Gravity.SpinSymbol.extension, ``Gravity.SpinRealization.fixed]),
      (``Gravity.SpinContinuum.iterated, copy ++ [``Gravity.SpinChart.canonical,
        ``Gravity.SpinSymbol.symbol, ``Gravity.SpatialEnergy.uniformWitness,
        ``Gravity.SpatialEnergy.differentiate, ``Gravity.SpatialEnergy.principal,
        ``Gravity.SpatialEnergy.commutator, ``Gravity.SpatialEnergy.filteredGradient]),
      (``Gravity.HamiltonLimit.hamilton, [``Gravity.SpatialEnergy.uniformWitness,
        ``Gravity.HamiltonLimit.pass, ``Gravity.HamiltonLimit.limitDerivative,
        ``Gravity.HamiltonLimit.jointLimit, ``Gravity.HamiltonLimit.tests]),
      (``Gravity.HarmonicFlow.constrained, [``Gravity.HarmonicJets.normalZero,
        ``Gravity.HarmonicJets.bianchi, ``Gravity.HarmonicJets.stressDivergence,
        ``Gravity.HarmonicJets.gaugeDivergence, ``Gravity.HarmonicJets.wave,
        ``Gravity.HarmonicFlow.uniqueness, ``Gravity.SpatialEnergy.byParts]),
      (``Gravity.SpinPulse.central, [``Gravity.SpinPulse.displaced, ``Gravity.SpinPulse.step,
        ``Gravity.SpinPulse.start, ``Gravity.SpinPulse.read, ``Gravity.SpinChart.canonical,
        ``Gravity.SpinDynamics.comparison, ``Gravity.SpinRows.initial, ``Gravity.ScalarProbe.central]),
      (``Gravity.ScalarLocalization.spatial,
        [``Gravity.ScalarLocalization.localize, ``Gravity.ScalarProbe.polarize]),
      (``Gravity.ScalarProbe.reconstruct, [``Gravity.ScalarProbe.determinant]),
      (``Gravity.ScalarProbe.separate, [``Gravity.ScalarProbe.central]),
      (``Gravity.FilteredEnergy.uniform,
        [``Gravity.FilteredEnergy.derivative, ``Gravity.SpinExtension.filterBound]),
      (``Gravity.ScalarVariation.component, [``Gravity.ScalarVariation.first]),
      (``Gravity.Variation.weakToEinstein, [``Gravity.Canonical.fieldEquation])] do
    let used := dependencies env root {}
    for dep in expected do
      unless used.contains dep do
        throwError "{root} no longer references {dep} through its proof"
    logInfo m!"Checked {expected.length} proof dependencies for {root}."
