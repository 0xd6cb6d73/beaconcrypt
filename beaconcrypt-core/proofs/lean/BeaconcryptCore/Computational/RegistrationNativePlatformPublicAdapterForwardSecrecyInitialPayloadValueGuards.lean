-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayload
/-! Compiled-value guards for the live initial-payload forward-secrecy endpoint `ForwardSecrecy.initial_payload_lor_with_resources`, which is stated at the startup check `pure true` and the unified startup Ed contract of the configuration.

The positive guard checks that the endpoint's proof value reaches the actual initialized production profile with its bit sampled first, the unified startup Ed contract, the exact session compiler of the live initial route, the selection loss of the root hop, the INIT core loss of the cell hop, the CTX privacy loss, the CTX key-alias loss and its bound, the probe game of the cell service, and the full-output CTX validation reduction. The negative guard checks that it reaches neither the lane-I hidden material comparison nor the legacy prefix-validation reduction. This module declares nothing. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadValueGuards

#guard_full_output_values RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.sampledProductionProfile,
  RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract,
  RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.compile,
  RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.loss,
  RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss,
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.loss,
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss,
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias,
  RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.targetProbe_game,
  AdaptiveCtxFullOutputValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterForwardSecrecy.initial_payload_lor_with_resources excludes [
  RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.source_distance,
  AdaptiveCtxPrefixValidation.validationReduction]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyInitialPayloadValueGuards
