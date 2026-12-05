-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullOutputValueGuards
/-! The public full-output loss definitions do not use either the old tag-only integrity loss or its validation reduction. These checks inspect declaration values transitively, rather than only their types or imports. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace BeaconcryptCore.Computational

#guard_full_output_values RegistrationNativePlatformPublicAdapterFullOutputSecurity.lorLoss excludes [
  PqxdhRecordLiftIdeal.integrityLoss,
  AdaptiveCtxPrefixValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterFullOutputSecurity.appLoss excludes [
  PqxdhRecordLiftIdeal.integrityLoss,
  AdaptiveCtxPrefixValidation.validationReduction]

#guard_full_output_values RegistrationNativePlatformPublicAdapterRecordFullOutputSecurity.targetLoss excludes [
  PqxdhRecordLiftIdeal.integrityLoss,
  AdaptiveCtxPrefixValidation.validationReduction]

end BeaconcryptCore.Computational
