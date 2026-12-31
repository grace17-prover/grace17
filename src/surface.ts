// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The surface elaborator, in the modules of src/surface/; this module
// exports its public interface.
export { SurfaceError } from "./surface/errors.ts";
export type { ElaboratedModule, HypothesisPattern, SurfaceBaseline, SurfaceClassRecord, SurfaceDatatypeRecord, SurfaceEnvironmentDelta, SurfaceEnvironmentIndex, SurfaceEvaluation, SurfaceInstanceRecord, SurfaceModuleRecord, SurfaceNotationRecord, SurfaceRegistrationRecord, SurfaceSorry, SurfaceStructureParent, SurfaceStructureRecord, SurfaceTacticRecord, SurfaceTheoremLocation, SurfaceWarning } from "./surface/types.ts";
export { forkSurfaceEnvironment, moveSurfaceEnvironment, releaseCheckedTheorems, setDeclarationCacheScope, setSurfaceTraceCapture } from "./surface/state.ts";
export type { DeclarationCacheScope } from "./surface/state.ts";
export { applicationProjections, captureSurfaceBaseline, classReport, datatypeReport, decodeSurfaceEnvironmentDelta, decodeSurfaceEnvironmentIndex, encodeSurfaceEnvironmentDelta, encodeSurfaceEnvironmentIndex, exportSurfaceEnvironmentDelta, exportSurfaceEnvironmentIndex, installSurfaceEnvironmentIndex, instanceReport, mergeSurfaceEnvironmentDelta, moduleReport, notationReport, registrationReport, tacticReport } from "./surface/environment-index.ts";
export type { ElaborateModuleOptions, TheoremFailure } from "./surface/syntax.ts";
export { elaborateModule } from "./surface/module.ts";
export { largeCardinalRegistrations } from "./surface/registrations.ts";
export { setLibraryDeclarationLocator } from "./surface/proof-expressions.ts";
