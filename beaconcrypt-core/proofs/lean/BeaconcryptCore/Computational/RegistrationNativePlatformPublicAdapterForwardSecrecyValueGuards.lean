-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecy
import BeaconcryptCore.Computational.PqxdhFirstRecordConfidentialityComplete
/-! Compiled-value guards for the live record forward-secrecy endpoint `ForwardSecrecy.record_lor_with_resources`.

The positive guard checks that the endpoint's proof value reaches the full-output CTX validation reduction and its random-validation continuation bound, the live-disclosure execution profile, the KEM selection loss of the root hop, the correlated Extract family advantage, the selected-parent primitive bound, the known-key and live CTX privacy theorems, the CTX key-alias loss and its privacy bound, and the nonce loss. The negative guard checks that it reaches neither the legacy prefix-validation reduction, nor the related-family advantage, nor the legacy first-record confidentiality theorem, nor the authenticated evolving-secrecy bound. This module declares nothing. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyValueGuards

#guard_full_output_values RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources includes [
  AdaptiveCtxFullOutputValidation.validationReduction,
  CtxNonceAeadFullOutputValidation.randomValidationContinuation_le,
  RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile,
  RegistrationNativePlatformPublicAdapterLiveFsKemExecution.kemLoss,
  PqxdhCorrelatedExtractFamily.advantage,
  RawCtxSelectedParentSecrecy.primitive_bound,
  RegistrationNativePlatformPublicAdapterKnownKeyCtxPrivacy.privacy,
  RegistrationNativePlatformPublicAdapterLiveFsCtxPrivacy.privacy,
  RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.ctxAliasLoss,
  RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy.privacy_alias,
  RegistrationNativePlatformPublicAdapterLiveFsNonceBound.nonceLoss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterForwardSecrecy.record_lor_with_resources excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  RegistrationNativeRelatedFamily.advantage,
  PqxdhFirstRecordConfidentialityComplete.first_record_confidentiality_complete,
  PqxdhAuthenticatedEvolvingSecrecy.bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterForwardSecrecyValueGuards
