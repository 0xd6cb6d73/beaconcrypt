-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsWorkBill
import BeaconcryptCore.Computational.AdaptiveCtxPrefixValidation
import BeaconcryptCore.Computational.PqxdhRecordLiftIdeal
import BeaconcryptCore.Computational.RegistrationNativeRelatedFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaqueSource
import BeaconcryptCore.Computational.PqxdhDeploymentLaterServerGame
import BeaconcryptCore.Computational.PqxdhDeploymentLaterHeadlineLor
/-! Compiled-value guards on the components of the archival later-disclosure losses (A-FA-27a).

The archival later-disclosure loss is built from the prefix losses `LaterDisclosurePrefix.prefixLoss`/`appPrefixLoss`, the key-stage losses `LaterDisclosureKeyStage.lorLoss`/`appLoss`, the record losses `LaterDisclosureSkeleton.observedLoss`/`recordLoss`/`appRecordLoss`, the hidden World client `LaterDisclosureWorldInterpreter.work` and the CTX bill `LaterDisclosureBills.bill`. For each of these nine roots the negative guard checks, on declaration values rather than types or imports, that the root reaches none of six legacy constants: the old prefix-validation reduction, the old tag-only integrity loss, the DH-first related-family advantage, the DH-first uniform-source initial loss, the legacy later-disclosure Server game and the legacy later-disclosure LR theorem. Because the value walker drops constants whose values are never used, a passing negative guard alone could be vacuous, so each root is paired with a positive guard on the same root naming a constant its value genuinely uses: the indexed-game loss for the prefix losses, the generic key-stage loss for the key-stage losses, the full-output CTX authentication loss for the record losses, the World client body and its environment for `work`, and the first-phase bill and the post bill for `bill`. The guards on the endpoint losses themselves stay with A-FA-27. This module declares nothing. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureComponentGuards

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss includes [
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.loss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss includes [
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.loss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss includes [
  RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss includes [
  RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.loss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observedLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.observedLoss includes [
  RegistrationNativeRecordViewFullOutputCrypto.authLoss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.recordLoss includes [
  RegistrationNativeRecordViewFullOutputCrypto.authLoss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appRecordLoss includes [
  RegistrationNativeRecordViewFullOutputCrypto.authLoss]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work includes [
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith,
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill excludes [
  AdaptiveCtxPrefixValidation.validationReduction,
  PqxdhRecordLiftIdeal.integrityLoss,
  RegistrationNativeRelatedFamily.advantage,
  RegistrationNativePlatformG3UniformOpaqueSource.initialLoss,
  PqxdhDeploymentLaterServerGame.game,
  PqxdhDeploymentLaterHeadlineLor.ce_lor_later]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLaterDisclosureBills.bill includes [
  RegistrationNativePlatformPublicAdapterLaterDisclosureBills.firstBill,
  RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postBill]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureComponentGuards
