-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive
/-! The current actual Beacon initial record executor and arbitrary supplied 108-byte cells use the same ordinary selected-key client. The selected key is present only in the component interpreter; its executable Finish receives nonce12, seed64 and root-free source metadata. All source results, ambient state and the same mutable cache survive. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled
open CtxRomAuth
open RegistrationBeaconBoundSource (PublicAgreement)
open PqxdhSecretInputKdf (RootOutput)
variable {Auxiliary : Type}

/-- The actual supplied-material source continuation is the key-free ordinary client, with its full Rust result and native shared poststate. -/
theorem joined (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (descriptor : PublicAgreement) (key : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput)
    (seed : PqxdhRecordLiftSeed.Seed) (ambient : Auxiliary) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (RegistrationBeaconBoundSource.fromOutput source writer descriptor (PqxdhDeploymentHiddenLayout.joinOutput (key, nonce) seed)).run
        (ambient, before.cache) =
      (fun result => (result.1, (ambient, result.2.cache))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto key)
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor nonce seed)).run before := by
  rw [RegistrationBeaconSeed.program_source, RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.program]
  have compiled := congrArg (Functor.map (fun result => (result.1, (ambient, result.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.joined_client source descriptor key nonce seed before)
  simpa only [Functor.map_map] using compiled.symm

/-- The literal actual record executor at its real fromRoot output has that same CTX client; no caller source, callback, key or whole-run equality is assumed. -/
theorem source (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (erased : Std.Array U8 227#usize) (descriptor : PublicAgreement) (root : RootOutput)
    (ambient : Auxiliary) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (RegistrationBeaconRecordExecutor.execute source writer (RegistrationBeaconBoundSource.atRoot descriptor root)).run
        (ambient, before.cache) =
      (fun result => (result.1, (ambient, result.2.cache))) <$>
        (simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode source.crypto
          (RawCtxSourceOpen.sourceKey (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor
            (PqxdhServerAuthKeySchedule.fromRoot source root))))
          (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedOpen.client descriptor
            (RawCtxSourceOpen.sourceNonce (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.input descriptor
              (PqxdhServerAuthKeySchedule.fromRoot source root)))
            (PqxdhOrderedChainHybrids.nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1,
              (PqxdhServerAuthKeySchedule.fromRoot source root).2))).run before := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFinishPrimitive.source source writer erased descriptor root ambient before.cache]
  have compiled := congrArg (Functor.map (fun result => (result.1, (ambient, result.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadSelectedFinishSource.client_program source descriptor
      (PqxdhServerAuthKeySchedule.fromRoot source root) before)
  simpa only [Functor.map_map] using compiled.symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFinishCompiled.source
