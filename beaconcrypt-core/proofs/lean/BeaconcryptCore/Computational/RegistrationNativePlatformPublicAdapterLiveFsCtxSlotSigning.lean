-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotSampledWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotResponseHash
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordBuildPublish

/-! Actual response signing keeps the original credential sampler and appends its exact signing attempt after the returned reply. Response hashing uses the same precharged shared-ROM callback. The complete reached Word, all historical receipts and both CTX histories remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Append the actual returned signing attempt without changing its reached current or historical state. -/
def signingState (receipt : RegistrationSigningShared.Receipt)
    (before : State n source P KemSK) : State n source P KemSK :=
  (({ before.1.1 with server := { before.1.1.server with world :=
    { before.1.1.server.world with signing := before.1.1.server.world.signing ++ [receipt] } } }, before.1.2), before.2)

/-- The original signing-receipt callback is a pure complete-state update with no new query. -/
noncomputable def signingReceipt (receipt : RegistrationSigningShared.Receipt) : ServiceM n source P KemSK Unit :=
  fun before => pure ((), signingState receipt before)

/-- Literal response signing preserves original response-hash charges, credential work and returned-attempt timing. -/
noncomputable def signing (credential : RegistrationNativeMldsa.Credential source) :
    QueryImpl RegistrationSigningShared.Spec (ServiceM n source P KemSK)
  | .hash request => responseHash (RegistrationInputs.hashBytes request)
  | .sign request payload digest => do
      let reply ← sampledWord (RegistrationNativeMldsa.owned source credential request)
      signingReceipt ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes reply⟩, digest⟩
      pure reply

private theorem signing_state_pure_apply {A S : Type} {m : Type → Type} [Monad m]
    (value : A) (before : S) : (pure value : StateT S m A) before = pure (value, before) := rfl

/-- The literal attempt update retains every full original Word coordinate and all CTX state in both modes. -/
theorem signing_receipt_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (receipt : RegistrationSigningShared.Receipt) (before : State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((signingReceipt receipt).run before))).run ctx =
    (fun result => (result, ctx)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH fun current => pure ((),
          { current with server := { current.server with world :=
            { current.server.world with signing := current.server.world.signing ++ [receipt] } } })).run
              (projectState key ctx.2.cache before)) := by
  simp only [signingReceipt, StateT.run, simulateQ_pure, signing_state_pure_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
    StateT.run, map_pure, simulateQ_pure]
  rfl

private def sourceSigningState (receipt : RegistrationSigningShared.Receipt)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  (({ before.1.1 with server := { before.1.1.server with world :=
    { before.1.1.server.world with signing := before.1.1.server.world.signing ++ [receipt] } } }, before.1.2), before.2)

private theorem signing_state_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (receipt : RegistrationSigningShared.Receipt) (before : State n source P KemSK) :
    projectState key cache (signingState receipt before) =
      sourceSigningState receipt (projectState key cache before) := rfl

/-- Appending the actual attempt preserves the complete local initialized-prefix invariant. -/
theorem signing_state_prefix (key : CtxKey) (receipt : RegistrationSigningShared.Receipt)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) : PrefixInv key ctx (signingState receipt before) := held

/-- Source-only response bookkeeping changes CTX state only for the actually reached hash callback. -/
def afterSigning (query : RegistrationSigningShared.Spec.Domain)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (after : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    Nat × AdaptiveCtxDynamicKnownKeys.SourceState :=
  match query with
  | .hash request => (ctx.1, Known.afterHash (RegistrationInputs.hashBytes request) ctx.2
      after.1.1.server.world.world.primitive.2)
  | .sign _ _ _ => ctx

private theorem signing_state_map_apply {A B S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

/-- Every actual signing request retains its original full Word reply/state and complete CTX bookkeeping. -/
theorem signing_source
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source) (query : RegistrationSigningShared.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Known.source real decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((signing credential query).run before))).run ctx =
    (fun result => (result, afterSigning query ctx result.2)) <$>
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH credential query).run
          (projectState key ctx.2.cache before)) := by
  cases query with
  | hash request =>
      exact response_hash_source real decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held
  | sign request payload digest =>
      simp only [signing, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.signingH,
        afterSigning, StateT.run_bind, StateT.run_pure]
      simp only [signingReceipt, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH,
        StateT.run, map_pure, bind_pure_comp]
      simp only [simulateQ_map, signing_state_map_apply, Functor.map_map, signing_state_source]
      simpa only [StateT.run, Functor.map_map, sourceSigningState] using congrArg
        (fun actual => (fun result : (RegistrationSigningShared.SignReply ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState) =>
          ((result.1.1, sourceSigningState
            ⟨⟨request.public_key, payload, RegistrationSigningTrace.replyBytes result.1.1⟩, digest⟩ result.1.2),
            result.2)) <$> actual)
        (sampled_word_source real decode ctxCrypto key crypto world stop direction ordinal
          (RegistrationNativeMldsa.owned source credential request) before ctx)

/-- Every actual signing query derives its full post-prefix from the original sampler or shared hash support. -/
theorem signing_prefix
    (real : Bool) (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (credential : RegistrationNativeMldsa.Credential source) (query : RegistrationSigningShared.Spec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationSigningShared.Spec.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Known.source real decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((signing credential query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  cases query with
  | hash request =>
      exact response_hash_prefix real decode ctxCrypto key crypto world stop direction ordinal
        (RegistrationInputs.hashBytes request) before ctx held result supported
  | sign request payload digest =>
      simp only [signing, StateT.run_bind, StateT.run_pure] at supported
      simp only [signingReceipt, StateT.run, bind_pure_comp] at supported
      simp only [map_pure, bind_pure_comp, simulateQ_map, signing_state_map_apply, support_map] at supported
      obtain ⟨raw, reached, rfl⟩ := supported
      exact signing_state_prefix key _ raw.1.2 raw.2
        (sampled_word_prefix real decode ctxCrypto key crypto world stop direction ordinal
          (RegistrationNativeMldsa.owned source credential request) before ctx held raw reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signingState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signingState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signingReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signingReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_receipt_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_receipt_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_state_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_state_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterSigning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.afterSigning

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing includes [
  BeaconcryptCore.Computational.RegistrationNativeMldsa.owned,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampledWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.responseHash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signingReceipt]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.sampled_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.response_hash_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.signing_state_prefix]
