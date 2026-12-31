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
  let spacetime := [``Gravity.TorusPointwise.Smooth, ``Gravity.TorusSpacetime.Smooth, ``Gravity.TorusSpacetime.jet,
    ``Gravity.TorusFirstVariation.equation, ``Gravity.TorusFirstVariation.localForm, ``Gravity.TorusEuler.regular]
  let chartInputs := spacetime ++ [``Gravity.TorusOrthogonal.Domain.mk, ``Gravity.TorusPivot.Valid,
    ``Gravity.TorusConcrete.region, ``Gravity.TorusTetrad.chart,
    ``Gravity.TorusLocalAtlas.Local.mk, ``Gravity.TorusSmoothDensity.SmoothAt.mk,
    ``Gravity.TorusFamilies.Smooth, ``Gravity.TorusLocalAtlas.samples]
  let actionInputs := chartInputs ++ [``Gravity.TorusLagrangian.Represents, ``Gravity.TorusLagrangian.Potential.mk,
    ``Gravity.TorusSecond.SmoothDensity.mk, ``Gravity.TorusLagrangian.variation]
  let physicalInputs := actionInputs ++ [``Gravity.TorusPhysical.Differential.mk, ``Gravity.TorusPhysical.Frames.mk,
    ``Gravity.TorusWaveOrbit.Coefficients.mk, ``Gravity.TorusWaveOrbit.RegularField,
    ``Gravity.TorusFlux.Variation.mk, ``Gravity.TorusFlux.Commutator, ``Gravity.TorusPrincipal.Matches,
    ``Gravity.TorusPrincipal.Correction.mk, ``Gravity.TorusFlux.Data.mk, ``Gravity.TorusMaterial.Chart.mk]
  let linearization := physicalInputs ++ [``Gravity.TorusFrozen.Linearization.mk,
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
    ``Gravity.TorusDensity.Representation.mk, ``Gravity.TorusDensity.Atlas.mk, ``Gravity.TorusFrame.Frame.mk,
    ``Gravity.TorusRecovery.SplitField, ``Gravity.TorusADM.Split.mk,
    ``Gravity.TorusBianchi.Region.mk, ``Gravity.TorusPropagation.harmonic, ``Gravity.TorusEinstein.constraints,
    ``Gravity.TorusCauchy.Data.mk, ``Gravity.TorusCauchy.constraints,
    ``Gravity.TorusInitialSlice.Starts, ``Gravity.TorusPreparation.initial]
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
      ``Gravity.TorusRealization.realization, ``Gravity.TorusFrozen.realization,
      ``Gravity.TorusPhysical.realization, ``Gravity.TorusSecond.realization,
      ``Gravity.TorusLocalAtlas.realization, ``Gravity.TorusConcrete.realization, ``Gravity.TorusDynamical.realization,
      ``Gravity.TorusRecovery.realization,
      ``Gravity.TorusFieldLimit.realization, ``Gravity.TorusEinsteinLimit.realization,
      ``Gravity.TorusCauchyLimit.realization, ``Gravity.TorusEndToEnd.realization,
      ``Gravity.TorusTheorem.realization] do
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
  let some concrete := env.find? ``Gravity.TorusPhysical.realization | throwError "Missing physical theorem"
  let derived := [``Gravity.TorusFrozen.Linearization, ``Gravity.TorusLinear.HessianForm,
    ``Gravity.TorusPrincipal.Cone, ``Gravity.TorusWave.Regular, ``Gravity.TorusKernel.Lipschitz,
    ``Gravity.TorusStability.Control, ``Gravity.TorusCoercive.Lower]
  for name in physicalInputs do
    let some d := env.find? name | throwError "Missing {name}"
    let used := d.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in derived do
      if used.contains dep then throwError "Derived condition {dep} in {name}"
  for dep in forbidden ++ finiteTests ++ derived ++ [``Gravity.SpinRealization.Trajectory,
      ``Gravity.EinsteinLimit.Limit, ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All] do
    let input := concrete.type.find? fun e =>
      match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false
    if input.isSome then throwError "Unexpected input {dep} to {concrete.name}"
  let some action := env.find? ``Gravity.TorusSecond.realization | throwError "Missing action theorem"
  let constructed := [``Gravity.TorusPhysical.Differential, ``Gravity.TorusFlux.Variation,
    ``Gravity.TorusPrincipal.Matches, ``Gravity.TorusConstitutive.Regular,
    ``Gravity.TorusFlux.Commutator, ``Gravity.TorusSymbol.change, ``Gravity.TorusSymbol.positionVariation]
  for name in actionInputs do
    let some d := env.find? name | throwError "Missing {name}"
    let used := d.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in constructed do
      if used.contains dep then throwError "Hamiltonian input {dep} in {name}"
  for dep in forbidden ++ finiteTests ++ derived ++ constructed ++ [``Gravity.SpinRealization.Trajectory,
      ``Gravity.EinsteinLimit.Limit, ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All] do
    let input := action.type.find? fun e =>
      match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false
    if input.isSome then throwError "Unexpected input {dep} to {action.name}"
  let some chart := env.find? ``Gravity.TorusLocalAtlas.realization | throwError "Missing atlas theorem"
  let calculated := [``Gravity.TorusSecond.SmoothDensity, ``Gravity.TorusLagrangian.Represents,
    ``Gravity.TorusBlocks.Fits, ``Gravity.TorusWaveOrbit.Coefficients, ``Gravity.TorusLagrangian.second,
    ``Gravity.TorusDensityHessian.Regular, ``Gravity.TorusLagrangian.Potential]
  for name in chartInputs do
    let some d := env.find? name | throwError "Missing {name}"
    let used := d.type.getUsedConstants.foldl (fun a n => dependencies env n a)
      (dependencies env name {})
    for dep in calculated do
      if used.contains dep then throwError "Computed density input {dep} in {name}"
  for dep in forbidden ++ finiteTests ++ derived ++ constructed ++ calculated ++
      [``Gravity.SpinRealization.Trajectory, ``Gravity.EinsteinLimit.Limit,
       ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All] do
    let input := chart.type.find? fun e =>
      match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false
    if input.isSome then throwError "Unexpected input {dep} to {chart.name}"
  let some density := env.find? ``Gravity.TorusConcrete.realization | throwError "Missing density theorem"
  for dep in forbidden ++ finiteTests ++ derived ++ constructed ++ calculated ++
      [``Gravity.TorusLegendre.Coefficients, ``Gravity.TorusDensity.Atlas,
       ``Gravity.TorusDensity.Representation, ``Gravity.TorusLocalAtlas.Local, ``Gravity.TorusCoordinates.Tetrad,
       ``Gravity.TorusSmoothDensity.SmoothAt, ``Gravity.TorusProduct.Acts, ``Gravity.TorusResponse.Realizes,
       ``Gravity.TorusCoordinates.Orthonormal, ``Gravity.SpinRealization.Trajectory,
       ``Gravity.EinsteinLimit.Limit, ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All] do
    if (density.type.find? fun e => match e with
      | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
      | _ => false).isSome then throwError "Unexpected input {dep} to {density.name}"
  let independent := [``Gravity.TorusRealization.Reference, ``Gravity.TorusConsistency.Bounded,
    ``Gravity.TorusFamilies.Smooth, ``Gravity.TorusEuler.Weak, ``Gravity.TorusConsistency.dH,
    ``Gravity.TorusDensity.Atlas, ``Gravity.TorusDensity.Representation, ``Gravity.TorusLocalAtlas.Local,
    ``Gravity.TorusRealization.Spectral, ``Gravity.TorusOrders.All, ``Gravity.TorusDynamical.Result,
    ``Gravity.TorusMomentumPath.phase, ``Gravity.SpinRealization.Trajectory]
  let excluded := [``Gravity.LocalVariation.Input, ``Gravity.GaugeVariation.Geometry,
    ``Gravity.GaugeVariation.Reduction, ``Gravity.HarmonicInitial.Data, ``Gravity.GaugeVariation.EinsteinScalar,
    ``Gravity.EinsteinLimit.ofTrajectories, ``Gravity.EinsteinLimit.conditional]
  let fieldOutputs := [``Gravity.TorusFieldLimit.Equations, ``Gravity.TorusReduced.equation,
    ``Gravity.TorusCurrent.wave, ``Gravity.TorusReduced.correction, ``Gravity.TorusEinstein.Einstein,
    ``Gravity.TorusRestricted.Laws, ``Gravity.TorusDecoded.Output,
    ``Gravity.TorusConstraintWave.wave, ``Gravity.TorusCarrier.linearWave,
    ``Gravity.TorusEinsteinLimit.Laws, ``Gravity.TorusStressBalance.gaugeBalance]
  for name in spacetime do
    let used := dependencies env name {}
    for dep in independent ++ excluded ++ fieldOutputs ++ [``Gravity.TorusRicci.ricci,
        ``Gravity.TorusPropagation.harmonic, ``Gravity.TorusEinstein.constraints] do
      if used.contains dep then throwError "Unexpected input {dep} in {name}"
  for name in [``Gravity.TorusRecovery.SplitField, ``Gravity.TorusADM.Split.mk,
    ``Gravity.TorusBianchi.Region.mk, ``Gravity.TorusPropagation.harmonic, ``Gravity.TorusEinstein.constraints] do
    let deps := dependencies env name {}
    for dep in independent ++ excluded ++ fieldOutputs ++ [``Gravity.TorusPulse.Matches, ``Gravity.TorusRecovery.Measured] do
      if deps.contains dep then throwError "Unexpected input {dep} in {name}"
  let cauchyInputs := [``Gravity.TorusCanonical.constraints, ``Gravity.TorusCauchy.Data.mk, ``Gravity.TorusCauchy.constraints,
    ``Gravity.TorusInitialSlice.Starts, ``Gravity.TorusPreparation.initial, ``Gravity.TorusPreparation.prepared]
  let external := [``Gravity.TorusEinstein.constraints, ``Gravity.TorusPropagation.harmonic,
    ``Gravity.TorusDynamical.lift, ``Gravity.TorusRicci.ricci, ``Gravity.TorusBianchi.curvature,
    ``Gravity.TorusCoordinateField.Γ, ``Gravity.TorusCoordinateField.C, ``Gravity.TorusRecovery.Measured]
  let canonical := dependencies env ``Gravity.TorusCanonical.constraints {}
  for dep in [``Gravity.TorusCauchy.constraints, ``Gravity.TorusCauchy.metric,
      ``Gravity.TorusCauchy.connection, ``Gravity.TorusCauchy.curvature,
      ``Gravity.TorusCauchy.Data.N, ``Gravity.TorusCauchy.Data.β] do
    if canonical.contains dep then throwError "Ambient data {dep} in intrinsic ADM constraints"
  for name in cauchyInputs do
    let used := dependencies env name {}
    for dep in independent ++ excluded ++ fieldOutputs ++ external ++ [``Gravity.TorusFirstVariation.equation] do
      if used.contains dep then throwError "Unexpected input {dep} in {name}"
    if name != ``Gravity.TorusInitialSlice.Starts && used.contains ``Gravity.TorusCoordinateField.field then
      throwError "Spacetime solution used to construct {name}"
  for root in [``Gravity.TorusDynamical.realization, ``Gravity.TorusRecovery.realization,
      ``Gravity.TorusFieldLimit.realization, ``Gravity.TorusEinsteinLimit.realization,
      ``Gravity.TorusCauchyLimit.realization, ``Gravity.TorusEndToEnd.realization,
      ``Gravity.TorusTheorem.realization] do
    let some dyn := env.find? root | throwError "Missing dynamical theorem"
    let extra := if [``Gravity.TorusTheorem.realization, ``Gravity.TorusEndToEnd.realization, ``Gravity.TorusCauchyLimit.realization].contains root
      then external ++ [``Gravity.TorusRealizedGraph.Setup, ``Gravity.TorusRealizedGraph.Output,
        ``Gravity.GraphProtocol.Ready, ``Gravity.TorusRealizedGraph.Physical,
        ``Gravity.GraphApparatus.Measures, ``Gravity.TorusMeasurement.Logical] else []
    let initial := if [``Gravity.TorusTheorem.realization, ``Gravity.TorusEndToEnd.realization].contains root then
      [``Gravity.TorusCauchy.constraints, ``Gravity.TorusSpatialConstraint.constraints,
        ``Gravity.TorusSliceDiff.Regular, ``Gravity.TorusGaussTrace.Skew,
        ``Gravity.TorusCopyRate.Bound, ``Gravity.TorusCopyRate.Prepared, ``Gravity.TorusSobolevLimit.Uniform,
        ``Gravity.GraphOneForm.Canonical] else []
    let calibration := if root == ``Gravity.TorusTheorem.realization then
      [``Gravity.TorusScheme.Coding, ``Gravity.TorusScheme.Profile, ``Gravity.SpinAtlas.Calibrated,
        ``Gravity.TorusSpinCalibrated.Calibration, ``Gravity.TorusSpinCalibrated.Realizes] else []
    for dep in calibration ++ independent ++ fieldOutputs ++ extra ++ initial ++ forbidden ++ finiteTests ++ derived ++ constructed ++ calculated do
      if (dyn.type.find? fun e => match e with
        | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
        | _ => false).isSome then throwError "Unexpected input {dep} to {dyn.name}"
    let used := dependencies env dyn.name {}
    for dep in excluded ++ [``Gravity.ScalarAction.Sector, ``Gravity.ScalarReadout.Coupling,
        ``Gravity.ScalarExperiment.construct, ``Gravity.ScalarReadout.identify] do
      if used.contains dep then throwError "Unexpected dependency {dep} in {dyn.name}"
  -- The decoder reads expectation values. It must not consult a continuum
  -- solution or the equation used to identify the limit.
  for name in [``Gravity.TorusDecoded.field, ``Gravity.TorusDecoded.experiment,
      ``Gravity.TorusDynamical.device, ``Gravity.TorusSpinAxes.setup] do
    let used := dependencies env name {}
    for dep in fieldOutputs ++ excluded ++ [``Gravity.TorusDynamical.lift,
        ``Gravity.TorusFirstVariation.equation, ``Gravity.TorusSpacetime.jet,
        ``Gravity.TorusInitialSlice.Starts, ``Gravity.TorusCanonical.constraints,
        ``Gravity.TorusCauchy.Data, ``Gravity.TorusBianchi.Region, ``Gravity.TorusRecovery.Measured] do
      if used.contains dep then throwError "Unexpected dependency {dep} of {name}"
  -- Inspect the corollary with just an existence hypothesis. The vacuum
  -- witness and the earlier abstract limit theorems play no role in its proof.
  let some dataProof := env.find? ``Gravity.TorusFromData.readout
    | throwError "Missing readout from Cauchy data"
  for dep in fieldOutputs ++ independent ++ [``Gravity.TorusDecoded.field,
      ``Gravity.TorusFromData.decoded, ``Gravity.TorusFirstVariation.equation] do
    if (dataProof.type.find? fun e => match e with
        | .forallE _ dom _ _ => dom.getUsedConstants.contains dep
        | _ => false).isSome then throwError "Unexpected premise {dep} in {dataProof.name}"
  let fromData := dependencies env dataProof.name {}
  for dep in excluded ++ [``Gravity.TorusLimit.conditional, ``Gravity.TorusVacuum.realization,
      ``Gravity.TorusVacuum.evolution, ``Gravity.TorusVacuum.data] do
    if fromData.contains dep then throwError "Unexpected dependency {dep} of {dataProof.name}"
  let decoded := dependencies env ``Gravity.TorusFromData.decoded {}
  for dep in [``Gravity.TorusDecoded.field, ``Gravity.TorusDecode.decode,
      ``Gravity.TorusSpinAxes.setup, ``Gravity.TorusDynamical.device,
      ``Gravity.TorusPreparation.initial, ``Gravity.TorusEmbedding.project] do
    unless decoded.contains dep do throwError "Missing {dep} in the Cauchy decoder"
  for dep in external ++ fieldOutputs ++ excluded ++ [``Gravity.TorusFromData.Evolution,
      ``Gravity.TorusFirstVariation.equation, ``Gravity.TorusSpacetime.jet,
      ``Gravity.TorusCanonical.constraints, ``Gravity.TorusInitialSlice.Starts] do
    if decoded.contains dep then throwError "Unexpected input {dep} to the Cauchy decoder"
  let evolution := dependencies env ``Gravity.TorusFromData.Evolution {}
  for dep in fieldOutputs ++ excluded ++ [``Gravity.TorusFromData.decoded,
      ``Gravity.TorusDynamical.lift, ``Gravity.TorusDecoded.field, ``Gravity.TorusRecovery.Measured] do
    if evolution.contains dep then throwError "Unexpected input {dep} to smooth existence"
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
    ``Gravity.SpinExistence.translate, ``Gravity.SpinExistence.glue,
    ``Gravity.Slab.mem, ``Gravity.Slab.bound,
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
  let symbol := [``Gravity.TorusFrozen.realization, ``Gravity.TorusPhysical.linearization,
    ``Gravity.TorusPrincipal.hessian, ``Gravity.TorusPrincipal.transfer, ``Gravity.TorusPrincipal.principalSum,
    ``Gravity.TorusPrincipal.cancel, ``Gravity.TorusPrincipal.lowerDerivative, ``Gravity.TorusFlux.parts,
    ``Gravity.TorusFlux.slots, ``Gravity.TorusSymbol.assemble, ``Gravity.TorusSymbol.second,
    ``Gravity.TorusSymbol.velocityDerivative, ``Gravity.TorusCharacteristics.cone,
    ``Gravity.TorusCharacteristics.mixed, ``Gravity.TorusCharacteristics.spatial,
    ``Gravity.HarmonicCone.timeSpace, ``Gravity.HarmonicCone.spaceSpace, ``Gravity.HarmonicCone.diagonal,
    ``Gravity.TorusMaterial.mass, ``Gravity.TorusMaterial.onto, ``Gravity.TorusMaterial.test,
    ``Gravity.TorusMultiplication.lift, ``Gravity.TorusSynthesis.onto,
    ``Gravity.TorusCoercive.regular, ``Gravity.TorusCoercive.lower, ``Gravity.TorusElliptic.uniform,
    ``Gravity.TorusElliptic.positive, ``Gravity.TorusElliptic.independent, ``Gravity.TorusElliptic.schur,
    ``Gravity.TorusShift.transport, ``Gravity.TorusShift.synthesis, ``Gravity.TorusShift.character,
    ``Gravity.TorusOrbit.multiplier, ``Gravity.TorusCommute.derivative, ``Gravity.TorusCommute.estimate,
    ``Gravity.TorusWaveOrbit.fluxSmooth, ``Gravity.TorusWaveOrbit.metricSmooth, ``Gravity.TorusScale.scale]
  let proof := dependencies env frozen.name {}
  for dep in replaced do
    if proof.contains dep then throwError "Unexpected use of {dep} in {frozen.name}"
  for (root, expected) in [(``Gravity.TorusRealization.realization, common),
      (``Gravity.TorusFrozen.realization, reference ++ common.filter (fun n => !replaced.contains n)),
      (``Gravity.TorusPhysical.realization, symbol),
      (``Gravity.TorusSecond.realization, [``Gravity.TorusPhysical.realization,
        ``Gravity.TorusSecond.differential, ``Gravity.TorusSecond.constitutive, ``Gravity.TorusLagrangian.momentum,
        ``Gravity.TorusLagrangian.timeRow, ``Gravity.TorusLagrangian.speedLaw, ``Gravity.TorusLagrangian.eliminateLaw,
        ``Gravity.TorusLagrangian.spaceRow, ``Gravity.TorusLagrangian.flowLaw, ``Gravity.TorusConstitutive.matchRows,
        ``Gravity.TorusConstitutive.smoothRemainder, ``Gravity.TorusConstitutive.variation, ``Gravity.TorusRows.rule,
        ``Gravity.TorusRows.difference, ``Gravity.TorusRows.conjugation, ``Gravity.TorusBessel.split,
        ``Gravity.TorusBessel.conjugation, ``Gravity.TorusBessel.stepLaw, ``Gravity.TorusBessel.reconstruct,
        ``Gravity.TorusJet.smoothDiff, ``Gravity.TorusGenerator.product, ``Gravity.TorusGenerator.derivative,
        ``Gravity.TorusGenerator.integrate, ``Gravity.TorusGenerator.angle]),
      (``Gravity.TorusVacuum.realization, [``Gravity.TorusFromData.readout,
        ``Gravity.TorusVacuum.evolution, ``Gravity.TorusVacuum.equation,
        ``Gravity.TorusVacuum.source, ``Gravity.TorusVacuum.starts, ``Gravity.TorusVacuum.adm]),
      (``Gravity.TorusFromData.readout, [``Gravity.TorusTheorem.realization,
        ``Gravity.TorusDecoded.identifies, ``Gravity.TorusRestricted.laws]),
      (``Gravity.TorusTheorem.realization, [``Gravity.TorusEndToEnd.realization,
        ``Gravity.TorusPointwise.equivalence,
        ``Gravity.TorusSmoothLift.smooth, ``Gravity.TorusSmoothLift.derivative, ``Gravity.TorusSmoothLift.estimate,
        ``Gravity.TorusSmoothFamily.quotient, ``Gravity.TorusSmoothFamily.near,
        ``Gravity.TorusADMOpen.extend, ``Gravity.TorusADMOpen.near, ``Gravity.TorusADMOpen.agree, ``Gravity.TorusADMOpen.reconstruct,
        ``Gravity.TorusSpatialOpen.stable,
        ``Gravity.Slab.extend, ``Gravity.Slab.monotone, ``Gravity.Slab.mem,
        ``Gravity.TorusDecoded.output, ``Gravity.TorusDecoded.identifies, ``Gravity.TorusDecoded.uniform,
        ``Gravity.TorusRestricted.laws, ``Gravity.TorusRestricted.ricciEq, ``Gravity.TorusRestricted.divergenceEq, ``Gravity.TorusRestricted.jets, ``Gravity.TorusRestricted.partialEq, ``Gravity.TorusRestricted.temporal,
        ``Gravity.SpinContinuum.construct,
        ``Gravity.SpinSymbol.symbol, ``Gravity.SpinSymbol.extension, ``Gravity.SpinSymbol.column,
        ``Gravity.SpinRealization.basis,
        ``Gravity.Continuation.continueOn, ``Gravity.Continuation.stay,
        ``Gravity.SpinExistence.translate, ``Gravity.SpinExistence.glue, ``Gravity.Slab.bound,
        ``Gravity.TorusPreparation.start,
        ``Gravity.TorusCopyRate.prepared, ``Gravity.TorusCopyRate.bound,
        ``Gravity.TorusSobolevLimit.uniform,
        ``Gravity.TorusRealizedGraph.useSetup, ``Gravity.TorusRealizedGraph.physical,
        ``Gravity.TorusUniqueness.uniqueness,
        ``Gravity.TorusPropagation.einstein,
        ``Gravity.TorusADMConstraint.equivalence,
        ``Gravity.TorusSpinCalibrated.calibration, ``Gravity.TorusSpinCalibrated.realize, ``Gravity.TorusSpinCalibrated.state,
        ``Gravity.TorusSpinPauli.pauli, ``Gravity.TorusSpinPauli.linear,
        ``Gravity.TorusSpinEncoder.near, ``Gravity.TorusSpinEncoder.localForm,
        ``Gravity.TorusSpinAxes.axis, ``Gravity.TorusSpinAxes.rotate, ``Gravity.TorusSpinAxes.gram,
        ``Gravity.TorusPolarized.orthonormal, ``Gravity.TorusPolarized.transverse, ``Gravity.TorusPolarized.tr, ``Gravity.TorusPolarized.symmetry,
        ``Gravity.TorusScreen.negative, ``Gravity.TorusScreen.normal, ``Gravity.TorusScreen.orth,
        ``Gravity.TorusSpinBasis.card, ``Gravity.TorusSpinBasis.unitary, ``Gravity.TorusSpinBasis.book,
        ``Gravity.TorusSpinRow.orthonormal, ``Gravity.TorusSpinRow.pair,
        ``Gravity.TorusSpinColumns.pair, ``Gravity.TorusSpinColumns.second, ``Gravity.TorusSpinColumns.split,
        ``Gravity.SpinBasis.rotate,
        ``Gravity.TorusSpinModes.ve, ``Gravity.TorusSpinModes.vv, ``Gravity.TorusSpinModes.ee,
        ``Gravity.SpinRecord.xy, ``Gravity.SpinRecord.xx, ``Gravity.SpinRecord.yy,
        ``Gravity.SpinMatch.equation, ``Gravity.SpinMatch.normalized, ``Gravity.SpinMatch.cross, ``Gravity.SpinMatch.edges, ``Gravity.SpinMatch.vertices,
        ``Gravity.TorusSamples.dot, ``Gravity.TorusSamples.separates,
        ``Gravity.TorusSampleEdges.dot, ``Gravity.TorusSampleEdges.eigen, ``Gravity.TorusSampleEdges.gradient,
        ``Gravity.TorusIncidence.bounds,
        ``Gravity.TorusCalibration.pair,
        ``Gravity.SpinAtlas.build,
        ``Gravity.SpinStretch.form,
        ``Gravity.SpinCompact.calibrated, ``Gravity.SpinCompact.extension,
        ``Gravity.SpinSwap.localSwap,
        ``Gravity.SpinTwist.symplectic]),
      (``Gravity.TorusEndToEnd.realization, [``Gravity.TorusCauchyLimit.realization,
        ``Gravity.TorusCopyRate.bound, ``Gravity.TorusCopyRate.prepared,
        ``Gravity.TorusSobolevLimit.uniform, ``Gravity.TorusSobolevLimit.large,
        ``Gravity.TorusGraph.iso,
        ``Gravity.GraphOneForm.canonical, ``Gravity.GraphOneForm.exactForm, ``Gravity.GraphOneForm.recover,
        ``Gravity.GraphBerry.berry, ``Gravity.GraphBerry.imag, ``Gravity.GraphBerry.real, ``Gravity.GraphBerry.polar, ``Gravity.GraphBerry.osc,
        ``Gravity.TorusEndToEnd.initialRead,
        ``Gravity.TorusADMConstraint.equivalence, ``Gravity.TorusADMConstraint.point, ``Gravity.TorusADMConstraint.hamiltonian, ``Gravity.TorusADMConstraint.momentum,
        ``Gravity.TorusCanonical.agrees, ``Gravity.TorusCanonical.kinetic, ``Gravity.TorusCanonical.lower, ``Gravity.TorusCanonical.sumDerivative, ``Gravity.TorusCanonical.covDerivative,
        ``Gravity.TorusSpatialDerivative.dShape, ``Gravity.TorusSpatialDerivative.dInv, ``Gravity.TorusSpatialDerivative.compatible, ``Gravity.TorusSpatialDerivative.component,
        ``Gravity.TorusGaussTrace.skew, ``Gravity.TorusGaussTrace.energy, ``Gravity.TorusGaussTrace.momentum,
        ``Gravity.TorusSliceMatter.energy, ``Gravity.TorusSliceMatter.momentum, ``Gravity.TorusSliceMatter.square,
        ``Gravity.TorusGauss.gauss, ``Gravity.TorusGauss.codazzi, ``Gravity.TorusGauss.rawSpace, ``Gravity.TorusGauss.rawTime,
        ``Gravity.TorusInduced.project, ``Gravity.TorusInduced.extrinsic,
        ``Gravity.TorusSliceDiff.regular, ``Gravity.TorusSliceDiff.lapse, ``Gravity.TorusSliceDiff.rate,
        ``Gravity.TorusPreparation.start, ``Gravity.TorusPreparation.copies,
        ``Gravity.TorusDynamical.realization,
        ``Gravity.TorusConcrete.generated, ``Gravity.TorusConcrete.atlas,
        ``Gravity.TorusLocalAtlas.identify, ``Gravity.TorusPhysical.linearization, ``Gravity.TorusFrozen.trajectories,
        ``Gravity.TorusMeasurement.logical,
        ``Gravity.SpinCopy.projectedEstimate, ``Gravity.SpinCopy.projectedLimit,
        ``Gravity.TorusIdentification.coefficients,
        ``Gravity.TorusPropagation.einstein, ``Gravity.TorusPropagation.propagate,
        ``Gravity.TorusRealizedGraph.continuous, ``Gravity.TorusRealizedGraph.useSetup, ``Gravity.TorusRealizedGraph.regular, ``Gravity.TorusRealizedGraph.physical,
        ``Gravity.TorusObservation.measured, ``Gravity.TorusObservation.phase,
        ``Gravity.TorusPhysicalMomentum.site, ``Gravity.TorusPhysicalMomentum.derivative, ``Gravity.TorusPhysicalMomentum.covector, ``Gravity.TorusPhysicalMomentum.harmonic,
        ``Gravity.TorusADMFlux.identify, ``Gravity.TorusADMFlux.action,
        ``Gravity.TorusNormalTrace.fullPair, ``Gravity.TorusNormalTrace.total, ``Gravity.TorusNormalTrace.contract, ``Gravity.TorusNormalTrace.divergence,
        ``Gravity.TorusShiftRate.derivative, ``Gravity.TorusShiftRate.equation,
        ``Gravity.TorusTranslationForm.dual,
        ``Gravity.TorusPointMomentum.point, ``Gravity.TorusPointMomentum.integral, ``Gravity.TorusPointMomentum.spatial,
        ``Gravity.TorusEuler.momentumPair,
        ``Gravity.TorusMetricVariation.differentiated,
        ``Gravity.TorusInstrument.plan, ``Gravity.TorusInstrument.stencil, ``Gravity.TorusInstrument.configure,
        ``Gravity.TorusSiteRead.smooth, ``Gravity.TorusSiteRead.joint,
        ``Gravity.GraphApparatus.measure, ``Gravity.GraphApparatus.finite, ``Gravity.GraphApparatus.copies,
        ``Gravity.GraphPacking.unit, ``Gravity.GraphPacking.perpendicular, ``Gravity.GraphPacking.smooth,
        ``Gravity.GraphCutoff.rotation, ``Gravity.GraphCutoff.extend, ``Gravity.GraphCutoff.cutoff,
        ``Gravity.GraphPeriodic.fine,
        ``Gravity.GraphLimit.refineObservation,
        ``Gravity.GraphProtocol.read, ``Gravity.GraphProtocol.canonicalPair,
        ``Gravity.GraphInterference.interference,
        ``Gravity.GraphStencil.make,
        ``Gravity.GraphNetwork.fixed,
        ``Gravity.GraphState.reduction,
        ``Gravity.GraphHeat.full,
        ``Gravity.GraphRank.rank, ``Gravity.GraphRank.recover, ``Gravity.GraphRank.canonical]),
      (``Gravity.GraphStencil.make, [``Gravity.GraphDirections.margin, ``Gravity.GraphDirections.localWeights, ``Gravity.GraphDirections.correct, ``Gravity.GraphDirections.approx,
        ``Gravity.GraphPatches.one, ``Gravity.GraphPatches.combine, ``Gravity.GraphPatches.cover, ``Gravity.GraphPatches.merge, ``Gravity.GraphPatches.separated,
        ``Gravity.GraphStencil.regular, ``Gravity.GraphStencil.threshold]),
      (``Gravity.GraphNetwork.fixed, [``Gravity.GraphProtocol.calibrate, ``Gravity.GraphProtocol.immersion,
        ``Gravity.GraphNetwork.correct, ``Gravity.GraphNetwork.exactMoment, ``Gravity.GraphNetwork.outgoing, ``Gravity.GraphNetwork.smoothWeight,
        ``Gravity.GraphSites.range]),
      (``Gravity.GraphLimit.refineObservation, [``Gravity.GraphLimit.split, ``Gravity.GraphLimit.limit, ``Gravity.GraphLimit.identity, ``Gravity.GraphLimit.edge,
        ``Gravity.GraphTest.difference, ``Gravity.GraphTest.tensor, ``Gravity.GraphTest.vanish,
        ``Gravity.GraphNetwork.row,
        ``Gravity.GraphPeriodic.refineGrid, ``Gravity.GraphPeriodic.neighbor,
        ``Gravity.GraphProtocol.commutator,
        ``Gravity.GraphState.reduction,
        ``Gravity.GraphHeat.recovered,
        ``Gravity.Information.graphForm]),
      (``Gravity.GraphProtocol.calibrate, [``Gravity.GraphHeat.common, ``Gravity.GraphHeat.window, ``Gravity.GraphHeat.positive,
        ``Gravity.GraphLog.regular, ``Gravity.GraphLog.left, ``Gravity.GraphLog.shiftExp,
        ``Gravity.GraphState.marginal, ``Gravity.GraphState.total,
        ``Gravity.GraphCoordinates.left, ``Gravity.GraphCoordinates.missing,
        ``Gravity.GraphRank.rank, ``Gravity.GraphRank.scale,
        ``Gravity.GraphProtocol.immersion]),
      (``Gravity.GraphProtocol.read, [``Gravity.GraphState.reduction,
        ``Gravity.GraphInterference.data, ``Gravity.GraphInterference.argument, ``Gravity.GraphInterference.inactive, ``Gravity.GraphInterference.interference, ``Gravity.GraphInterference.partialTrace,
        ``Gravity.GraphRank.recover,
        ``Gravity.GraphProtocol.immersion, ``Gravity.GraphProtocol.direct]),
      (``Gravity.GraphProtocol.commutator, [``Gravity.GraphHeat.row, ``Gravity.GraphHeat.recovered,
        ``Gravity.GraphState.reduction,
        ``Gravity.Information.double, ``Gravity.Information.graphForm]),
      (``Gravity.TorusCauchyLimit.realization, [``Gravity.TorusCauchyLimit.calibration,
        ``Gravity.TorusEinsteinLimit.realization,
        ``Gravity.TorusPreparation.start, ``Gravity.TorusPreparation.copies, ``Gravity.TorusPreparation.unique, ``Gravity.TorusPreparation.injective, ``Gravity.TorusPreparation.positionRead,
        ``Gravity.TorusInitialSlice.harmonic, ``Gravity.TorusInitialSlice.constraints, ``Gravity.TorusInitialSlice.curvature, ``Gravity.TorusInitialSlice.derivative, ``Gravity.TorusInitialSlice.scalarGradient,
        ``Gravity.TorusInitialSlice.temporal, ``Gravity.TorusInitialSlice.metricValue, ``Gravity.TorusInitialSlice.rawSpeed, ``Gravity.TorusInitialSlice.rawPosition,
        ``Gravity.TorusCauchy.harmonic, ``Gravity.TorusCauchy.speedSym, ``Gravity.TorusCauchy.velocitySym,
        ``Gravity.TorusGaugeData.harmonic, ``Gravity.TorusGaugeData.unique, ``Gravity.TorusGaugeData.change, ``Gravity.TorusGaugeData.lowerAdjust, ``Gravity.TorusGaugeData.identify,
        ``Gravity.TorusSpatialConstraint.sufficient, ``Gravity.TorusSpatialConstraint.spatialProjection, ``Gravity.TorusSpatialConstraint.matterProjection,
        ``Gravity.TorusSpatialConstraint.split, ``Gravity.TorusSpatialConstraint.trace, ``Gravity.TorusSpatialConstraint.projected, ``Gravity.TorusSpatialConstraint.normalProjection,
        ``Gravity.TorusBianchi.ricciValue, ``Gravity.TorusBianchi.metricSkew,
        ``Gravity.TorusSpacetime.original, ``Gravity.TorusSpacetime.first,
        ``Gravity.TorusSynthesis.unique]),
      (``Gravity.TorusEinsteinLimit.realization, [``Gravity.TorusFieldLimit.realization,
        ``Gravity.TorusPropagation.einstein, ``Gravity.TorusPropagation.propagate, ``Gravity.TorusPropagation.initial, ``Gravity.TorusPropagation.spatial,
        ``Gravity.TorusEinstein.initialTime, ``Gravity.TorusEinstein.temporalTrace, ``Gravity.TorusEinstein.temporalProjection, ``Gravity.TorusEinstein.reduced,
        ``Gravity.TorusEinstein.constrained, ``Gravity.TorusEinstein.difference, ``Gravity.TorusEinstein.reverseZero,
        ``Gravity.TorusUniqueness.uniqueness, ``Gravity.TorusUniqueness.estimate, ``Gravity.TorusUniqueness.zero, ``Gravity.TorusUniqueness.regular,
        ``Gravity.TorusEnergyBound.bound, ``Gravity.TorusEnergyBound.continuous, ``Gravity.TorusEnergyBound.positive,
        ``Gravity.TorusEnergyScale.sourceScale, ``Gravity.TorusEnergyScale.energyScale,
        ``Gravity.TorusPositive.positive, ``Gravity.TorusPositive.decomposition, ``Gravity.TorusPositive.schur, ``Gravity.TorusPositive.factor,
        ``Gravity.TorusEnergyCurrent.balance, ``Gravity.TorusEnergyCurrent.derivative,
        ``Gravity.TorusCarrier.cancel, ``Gravity.TorusCarrier.normDerivative, ``Gravity.TorusCarrier.wave,
        ``Gravity.TorusIntegral.conservation, ``Gravity.TorusIntegral.time, ``Gravity.TorusIntegral.space,
        ``Gravity.TorusUniform.At.diff, ``Gravity.TorusUniform.coefficient, ``Gravity.TorusUniform.clock, ``Gravity.TorusUniform.m, ``Gravity.TorusUniform.dm,
        ``Gravity.SpinDynamics.both,
        ``Gravity.TorusConstraintWave.interior, ``Gravity.TorusConstraintWave.propagation, ``Gravity.TorusConstraintWave.linear, ``Gravity.TorusConstraintWave.localize,
        ``Gravity.TorusStressBalance.gaugeBalance, ``Gravity.TorusStressBalance.scalar, ``Gravity.TorusStressBalance.lower, ``Gravity.TorusStressBalance.split, ``Gravity.TorusStressBalance.subtract,
        ``Gravity.TorusBalance.wave, ``Gravity.TorusBalance.geometric, ``Gravity.TorusBalance.gauge, ``Gravity.TorusBalance.mixed, ``Gravity.TorusBalance.expand,
        ``Gravity.TorusBianchi.identity, ``Gravity.TorusBianchi.ricciDerivative, ``Gravity.TorusBianchi.ricciValue, ``Gravity.TorusBianchi.contraction,
        ``Gravity.TorusBianchi.covariantSkew, ``Gravity.TorusBianchi.curvatureSkew, ``Gravity.TorusBianchi.compatible,
        ``Gravity.TorusContraction.cyclic, ``Gravity.TorusContraction.leftCovariant, ``Gravity.TorusContraction.rightCovariant,
        ``Gravity.TorusContraction.skewZero, ``Gravity.TorusContraction.product, ``Gravity.TorusContraction.productRight,
        ``Gravity.TorusCurvature.cyclic, ``Gravity.TorusCurvature.skew, ``Gravity.TorusCurvature.exteriorSkew, ``Gravity.TorusCurvature.densitySkew,
        ``Gravity.TorusCoordinateField.densityDiff, ``Gravity.TorusCoordinateField.scalarDiff,
        ``Gravity.TorusRicci.symmetric]),
      (``Gravity.TorusFieldLimit.realization, [``Gravity.TorusRecovery.realization,
        ``Gravity.TorusFieldLimit.derive,
        ``Gravity.TorusCurrent.equation, ``Gravity.TorusCurrent.value, ``Gravity.TorusCurrent.flux, ``Gravity.TorusCurrent.source, ``Gravity.TorusCurrent.raised, ``Gravity.TorusCurrent.constant,
        ``Gravity.TorusReduced.reduced, ``Gravity.TorusReduced.residual, ``Gravity.TorusReduced.slot,
        ``Gravity.TorusRicci.symmetric, ``Gravity.TorusRicci.traceSym, ``Gravity.TorusRicci.logDerivative, ``Gravity.TorusRicci.derivative,
        ``Gravity.TorusMetricFlux.entries, ``Gravity.TorusMetricFlux.read, ``Gravity.TorusMetricFlux.arbitrary, ``Gravity.TorusMetricFlux.cancel, ``Gravity.TorusMetricFlux.fluxDiff, ``Gravity.TorusMetricFlux.alongFlux,
        ``Gravity.TorusCoordinateField.directionDiff, ``Gravity.TorusCoordinateField.metricDiff, ``Gravity.TorusCoordinateField.fieldDiff,
        ``Gravity.TorusPartial.commute, ``Gravity.TorusPartial.translated, ``Gravity.TorusPartial.along,
        ``Gravity.TorusMetricVariation.derivative, ``Gravity.TorusMetricVariation.undifferentiated, ``Gravity.TorusMetricVariation.differentiated,
        ``Gravity.TorusMetricVariation.swap, ``Gravity.TorusMetricVariation.rateLine, ``Gravity.TorusMetricVariation.densityLine,
        ``Gravity.TorusJetCoefficients.value, ``Gravity.TorusJetCoefficients.temporal, ``Gravity.TorusJetCoefficients.spatial,
        ``Gravity.TorusEnvelope.remainder, ``Gravity.TorusEnvelope.product,
        ``Gravity.TorusJetDensity.split, ``Gravity.TorusJetDensity.identify, ``Gravity.TorusJetDensity.norm, ``Gravity.TorusJetDensity.scaled, ``Gravity.TorusJetDensity.value, ``Gravity.TorusJetDensity.tensor, ``Gravity.TorusJetDensity.field,
        ``Gravity.TorusFrameDensity.basis, ``Gravity.TorusFrameDensity.density, ``Gravity.TorusFrameDensity.gauge, ``Gravity.TorusFrameDensity.scalar, ``Gravity.TorusFrameDensity.first,
        ``Gravity.TorusBasis.connection, ``Gravity.TorusBasis.transformed, ``Gravity.TorusBasis.unique, ``Gravity.TorusBasis.quadratic, ``Gravity.TorusBasis.norm, ``Gravity.TorusBasis.scalar,
        ``Gravity.TorusPalatini.stationary, ``Gravity.TorusPalatini.stationaryGauge, ``Gravity.TorusPalatini.compatiblePair,
        ``Gravity.TorusPalatini.leg, ``Gravity.TorusPalatini.other, ``Gravity.TorusPalatini.lowerTrace,
        ``Gravity.TorusConnection.lift, ``Gravity.TorusConnection.gauge, ``Gravity.TorusConnection.contractedDerivative, ``Gravity.TorusConnection.derivative, ``Gravity.TorusConnection.trace, ``Gravity.TorusConnection.compatible,
        ``Gravity.TorusDensitized.onto, ``Gravity.TorusDensitized.involution, ``Gravity.TorusDensitized.variation, ``Gravity.TorusDensitized.volumeDerivative, ``Gravity.TorusDensitized.jacobi,
        ``Gravity.NormalVariation.jacobi]),
      (``Gravity.TorusRecovery.realization, [``Gravity.TorusDynamical.realization,
        ``Gravity.TorusRecovery.read, ``Gravity.TorusRecovery.identify, ``Gravity.TorusRecovery.determine, ``Gravity.TorusRecovery.reconstruct, ``Gravity.TorusRecovery.regular,
        ``Gravity.TorusPulse.measured, ``Gravity.TorusPulse.stay,
        ``Gravity.TorusHamiltonian.energyDifference, ``Gravity.TorusHamiltonian.integrated, ``Gravity.TorusHamiltonian.fixedMetric,
        ``Gravity.TorusProfiles.pure, ``Gravity.TorusProfiles.liftPosition, ``Gravity.TorusProfiles.liftGradient,
        ``Gravity.TorusDisplacement.central, ``Gravity.TorusDisplacement.unchanged, ``Gravity.TorusDisplacement.dualScalar, ``Gravity.TorusDisplacement.metric,
        ``Gravity.TorusScalarEnergy.value, ``Gravity.TorusScalarEnergy.spaceValue, ``Gravity.TorusScalarEnergy.timeValue, ``Gravity.TorusScalarEnergy.central,
        ``Gravity.TorusMatter.split, ``Gravity.TorusMatter.gravitational, ``Gravity.TorusMatter.offsetValue,
        ``Gravity.TorusIdentification.coefficients, ``Gravity.TorusIdentification.matrix, ``Gravity.TorusIdentification.localize, ``Gravity.TorusIdentification.product, ``Gravity.TorusIdentification.shifts, ``Gravity.TorusIdentification.time,
        ``Gravity.TorusCharacters.coordinate, ``Gravity.TorusCharacters.separate,
        ``Gravity.TorusPolarization.bilinear,
        ``Gravity.ScalarProbe.reconstruct,
        ``Gravity.TorusADM.spatial, ``Gravity.TorusADM.shift, ``Gravity.TorusADM.lapse, ``Gravity.TorusADM.domain, ``Gravity.TorusADM.volume, ``Gravity.TorusADM.normalValue,
        ``Gravity.TorusSlice.normal,
        ``Gravity.PulseLimit.tests,
        ``Gravity.SpinPulse.displaced]),
      (``Gravity.TorusDynamical.realization, [``Gravity.TorusDynamical.device, ``Gravity.SpinContinuum.construct,
        ``Gravity.TorusDynamical.fixed, ``Gravity.SpinContinuum.compare, ``Gravity.TorusDynamical.paths,
        ``Gravity.TorusDynamical.result, ``Gravity.TorusOrders.joint, ``Gravity.TorusDecode.joint,
        ``Gravity.TorusMeasurement.logical, ``Gravity.TorusFrozen.trajectories, ``Gravity.TorusPhysical.linearization,
        ``Gravity.TorusSecond.differential, ``Gravity.TorusLocalAtlas.identify, ``Gravity.TorusConcrete.atlas,
        ``Gravity.TorusWeakForm.weak, ``Gravity.TorusWeakForm.byParts, ``Gravity.TorusWeakForm.invariant,
        ``Gravity.TorusFirstVariation.pointwise, ``Gravity.TorusFirstVariation.smoothJet,
        ``Gravity.TorusEuler.reference, ``Gravity.TorusEuler.hamilton, ``Gravity.TorusEuler.canonicalLaw,
        ``Gravity.TorusEuler.firstVariation, ``Gravity.TorusEuler.momentumPair, ``Gravity.TorusMomentumPath.reference,
        ``Gravity.TorusMomentumPath.smooth, ``Gravity.TorusMomentumPath.shift, ``Gravity.TorusMomentumPath.fields,
        ``Gravity.TorusSpacetime.sampleValue, ``Gravity.TorusSpacetime.original,
        ``Gravity.TorusSpacetime.gradientValue, ``Gravity.TorusRegularPath.bounded,
        ``Gravity.TorusRegularPath.liftDown, ``Gravity.TorusRegularPath.spatial,
        ``Gravity.TorusRegularPath.temporal, ``Gravity.TorusRegularPath.translated]),
      (``Gravity.TorusConcrete.realization, [``Gravity.TorusLocalAtlas.realization,
        ``Gravity.TorusConcrete.atlas, ``Gravity.TorusConcrete.openRegion, ``Gravity.TorusConcrete.generated,
        ``Gravity.TorusTetrad.regular, ``Gravity.TorusTetrad.pivot, ``Gravity.TorusOrthogonal.frameLaw,
        ``Gravity.TorusOrthogonal.coordinates, ``Gravity.TorusOrthogonal.inverse,
        ``Gravity.TorusPivot.normalize, ``Gravity.TorusPivot.preserve, ``Gravity.TorusPivot.timeColumn,
        ``Gravity.TorusCoefficients.representation, ``Gravity.TorusCoefficients.surjective,
        ``Gravity.TorusCoefficients.smooth, ``Gravity.TorusCoefficients.blockSmooth,
        ``Gravity.TorusCoefficients.blockValue, ``Gravity.TorusCoefficients.static,
        ``Gravity.TorusCoefficients.kinetic, ``Gravity.TorusCoefficients.mixed,
        ``Gravity.TorusCovectors.kinetic, ``Gravity.TorusCovectors.mixed, ``Gravity.TorusCovectors.testPair,
        ``Gravity.TorusResponse.onto, ``Gravity.TorusResponse.existsMap, ``Gravity.TorusEncoding.acts,
        ``Gravity.TorusChain.raiseOrder, ``Gravity.TorusChain.chain, ``Gravity.TorusChain.shift,
        ``Gravity.TorusProduct.existsProduct, ``Gravity.TorusProduct.step,
        ``Gravity.TorusProduct.leibniz, ``Gravity.TorusProduct.recover]),
      (``Gravity.TorusLocalAtlas.realization, [``Gravity.TorusSecond.realization,
        ``Gravity.TorusLocalAtlas.frames, ``Gravity.TorusLocalAtlas.coefficients,
        ``Gravity.TorusLocalAtlas.identify, ``Gravity.TorusFamilies.density,
        ``Gravity.TorusFamilies.entries, ``Gravity.TorusFamilies.elements, ``Gravity.TorusFamilies.regular,
        ``Gravity.TorusComposition.smooth, ``Gravity.TorusComposition.finite, ``Gravity.TorusComposition.estimate,
        ``Gravity.TorusComposition.derivative, ``Gravity.TorusSmoothDensity.density, ``Gravity.TorusSmoothDensity.volume,
        ``Gravity.TorusSmoothDensity.hessian, ``Gravity.TorusSmoothDensity.directionSmooth,
        ``Gravity.TorusDensityHessian.represents, ``Gravity.TorusDensityHessian.fits, ``Gravity.TorusBlocks.full,
        ``Gravity.TorusBlocks.integral, ``Gravity.TorusBlocks.assembled, ``Gravity.TorusPointHessian.derivativeBlock,
        ``Gravity.TorusPointHessian.first, ``Gravity.TorusPointHessian.second, ``Gravity.TorusLocal.integral,
        ``Gravity.TorusDifferentiation.actionHessian, ``Gravity.TorusDifferentiation.second,
        ``Gravity.TorusDifferentiation.derivative, ``Gravity.TorusDifferentiation.line,
        ``Gravity.TorusLocal.jetRead, ``Gravity.TorusContinuous.synthesize, ``Gravity.TorusContinuous.bound,
        ``Gravity.TorusSummability.absolute, ``Gravity.TorusSummability.majorant]),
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
        ``Gravity.SpinExistence.extend, ``Gravity.SpinExistence.translate, ``Gravity.SpinExistence.glue,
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
      (``Gravity.Variation.weakToEinstein, [``Gravity.Canonical.fieldEquation]),
      (``Gravity.Equilibrium.jointClockPairing, [``Gravity.Equilibrium.clockDifferential,
        ``Gravity.Equilibrium.clockSlope]),
      (``Gravity.Equilibrium.balance, [``Gravity.Equilibrium.nullCone, ``Gravity.Composition.nullPair]),
      (``Gravity.Equilibrium.waveEquation, [``Gravity.Equilibrium.potential,
        ``Gravity.HarmonicJets.bianchi, ``Gravity.HarmonicJets.stressDivergence]),
      (``Gravity.Equilibrium.multiplier, [``Gravity.Equilibrium.potential,
        ``Gravity.HarmonicJets.bianchi])] do
    let used := dependencies env root {}
    for dep in expected do
      unless used.contains dep do
        logError m!"{root} no longer references {dep} through its proof"
    logInfo m!"Inspected {expected.length} proof dependencies for {root}."
