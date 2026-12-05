-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerDriver

/-! The actual pin-bound Init authentication controller keeps its original verification operands and charged shared-ROM hash. Literal callback composition preserves the full reached Word and original final current mask; source marginal and actual combined-prefix preservation use only the incoming local prefix, with no caller authentication/body/source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

/-- Original ML-DSA and Ed verification remain pure with their complete operands; each actual authentication hash is exactly one original charged World request. -/
noncomputable def authenticationCalls (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    QueryImpl RegistrationAuthenticationExecutor.Spec (OracleComp (EnvEffects n))
  | .hash request => do
      let digest ← (EnvEffects n).query (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))
      pure (.Some (RegistrationAuthenticationShared.digestArray digest))
  | .mldsa request => pure (RegistrationAuthenticationShared.verifyMldsa verify request)
  | .ed25519 request => pure (RegistrationAuthenticationShared.verifyEd25519 crypto request)

private theorem authentication_native_callbacks (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) :
    (World.nativeQueries (n := n) (source := source) (P := P) (KemSK := KemSK)) ∘ₛ authenticationCalls crypto verify =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticationCallbacksH crypto verify := by
  funext query
  cases query with
  | hash request =>
      simp only [QueryImpl.apply_compose, authenticationCalls, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, World.nativeQueries,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticationCallbacksH]
  | mldsa request => rfl
  | ed25519 request => rfl

private theorem authentication_native_program (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    simulateQ (World.nativeQueries (n := n) (source := source) (P := P) (KemSK := KemSK))
      (simulateQ (authenticationCalls crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticationCallbacksH crypto verify)
        (RegistrationAuthenticationExecutor.begin pin packet) := by
  rw [← QueryImpl.simulateQ_compose, authentication_native_callbacks]

/-- Actual complete pin-bound authentication runs the original controller and verification callbacks with one original final current-only native mask. -/
noncomputable def authentication (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    ServiceM n source P KemSK
      (RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication)) :=
  finishNative (simulateQ World.queries
    (simulateQ (authenticationCalls crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)))

private theorem authentication_run (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) (before : State n source P KemSK) :
    (authentication crypto verify pin packet).run before =
      (fun result => (result.1, ((maskNative result.2.1.1, result.2.1.2), result.2.2))) <$>
        (simulateQ World.queries (simulateQ (authenticationCalls crypto verify)
          (RegistrationAuthenticationExecutor.begin pin packet))).run before := rfl

private theorem authentication_native_run (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticateH crypto verify pin packet).run before =
      (fun result => (result.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1,
        result.2.1.2), result.2.2))) <$>
          (simulateQ World.nativeQueries (simulateQ (authenticationCalls crypto verify)
            (RegistrationAuthenticationExecutor.begin pin packet))).run before := by
  rw [authentication_native_program]
  rfl

/-- Complete actual Init authentication restores every original event, Rust outcome and reached native Word marginal through the original final mask, with all concrete callback laws supplied internally. -/
theorem authentication_source (authenticationCrypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((authentication authenticationCrypto verify pin packet).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticateH authenticationCrypto verify pin packet).run
          (projectState key ctx.2.cache before)) := by
  have law := World.program_source decode ctxCrypto key crypto world stop direction ordinal
    (simulateQ (authenticationCalls authenticationCrypto verify) (RegistrationAuthenticationExecutor.begin pin packet))
      before ctx held
  have mapped := congrArg (fun actual =>
    (fun result => (result.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1,
      result.2.1.2), result.2.2))) <$> actual) law
  rw [authentication_run, authentication_native_run]
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, projectState, projectWord, mask_native_source] using mapped

attribute [local irreducible] authentication authenticationCalls RegistrationAuthenticationExecutor.begin

/-- Every actual authentication outcome preserves the full changing combined prefix, deriving reached hash/cache/history facts internally and masking only current Native afterward. -/
theorem authentication_prefix (authenticationCrypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((authentication authenticationCrypto verify pin packet).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [authentication_run] at supported
  simp only [simulateQ_map, StateT.run_map] at supported
  rw [support_map] at supported
  obtain ⟨actual, reached, resultEq⟩ := supported
  rw [← resultEq]
  exact BuildPreservation.mask_word_prefix key actual.2 actual.1.2
    (World.program_prefix decode ctxCrypto key crypto world stop direction ordinal
      (simulateQ (authenticationCalls authenticationCrypto verify) (RegistrationAuthenticationExecutor.begin pin packet))
        before ctx held actual reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authenticationCalls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authenticationCalls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authenticationCalls includes [
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyMldsa,
  BeaconcryptCore.Computational.RegistrationAuthenticationShared.verifyEd25519,
  BeaconcryptCore.Refinement.RegistrationInputs.hashBytes]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authenticationCalls,
  BeaconcryptCore.Computational.RegistrationAuthenticationExecutor.begin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.queries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.authenticateH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_prefix includes [
  support_map]
