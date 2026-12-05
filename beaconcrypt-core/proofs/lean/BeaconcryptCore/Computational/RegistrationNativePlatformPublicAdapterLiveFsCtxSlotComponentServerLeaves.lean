-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconFinishObserved

/-! Actual Server agreement leaves retain their original auxiliary role state, uncounted callback coins, request journal and current-only masks. Every complete Word, provider, historical receipt, root cache and CTX coordinate is retained through the actual reached result; no caller source, body or poststate certificate is used. -/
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

/-- The actual classical callback commits its complete returned auxiliary role state, forwards the original uncounted coins and applies only the original final current mask. -/
noncomputable def auxiliary (work : StateT RegistrationServerRoleBackend.State ProbComp A) :
    ServiceM n source P KemSK A := finishNative (nativeWork fun before =>
  (fun result => (result.1, {before with server := {before.server with world :=
    {before.server.world with auxiliary := result.2}}})) <$>
      simulateQ ctxQueries (simulateQ Known.coin (work.run before.server.world.auxiliary)))

private theorem auxiliary_service_run (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) :
    (auxiliary work).run before =
      (fun result => (result.1, ((maskNative {before.1.1 with server := {before.1.1.server with world :=
        {before.1.1.server.world with auxiliary := result.2}}}, before.1.2), before.2))) <$>
          simulateQ ctxQueries (simulateQ Known.coin (work.run before.1.1.server.world.auxiliary)) := by
  simp only [auxiliary, finishNative, nativeWork, StateT.run, Functor.map_map]
  rfl

/-- Literal auxiliary work retains the same original coin computation and every reached Word/CTX field, with no World uniform charge added for forwarded coins. -/
theorem auxiliary_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((auxiliary work).run before))).run ctx =
      (fun result => ((result.1, ((maskNative {before.1.1 with server := {before.1.1.server with world :=
        {before.1.1.server.world with auxiliary := result.2}}}, before.1.2), before.2)), ctx)) <$>
          work.run before.1.1.server.world.auxiliary := by
  rw [auxiliary_service_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [coin_program_source]
  simp only [Functor.map_map]

/-- Every supported auxiliary callback derives the complete post-prefix internally from its actual reached role state, preserving all historical cuts and passive record markers. -/
theorem auxiliary_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT RegistrationServerRoleBackend.State ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((auxiliary work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [auxiliary_run, support_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := supported
  let updated : State n source P KemSK :=
    (({before.1.1 with server := {before.1.1.server with world :=
      {before.1.1.server.world with auxiliary := actual.2}}}, before.1.2), before.2)
  have updatedHeld : PrefixInv key ctx updated := held
  exact BuildPreservation.mask_word_prefix key ctx updated updatedHeld

section Primitive
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)

/-- The actual Server classical primitive uses its original converted identity, seed, role backend and complete auxiliary poststate. -/
noncomputable def primitive : QueryImpl RegistrationNativeKemInterface.OtherSpec (ServiceM n source P KemSK) :=
  fun query => auxiliary (RegistrationNativeKemBackend.serverOther setup checks representation seed query)

/-- Every actual classical primitive restores the entire original Word and unchanged CTX using the same original callback coins, without any source or invariant premise. -/
theorem primitive_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((primitive setup checks representation seed query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveOtherH setup checks representation seed query).run
            (projectState key ctx.2.cache before)) := by
  rw [primitive, auxiliary_run]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveOtherH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run,
    simulateQ_map, original_coins_source, Functor.map_map]
  rfl

/-- Actual Server classical support preserves the complete combined prefix with no condition on its reply or returned auxiliary role state. -/
theorem primitive_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationNativeKemInterface.OtherSpec.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((primitive setup checks representation seed query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  auxiliary_prefix decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativeKemBackend.serverOther setup checks representation seed query) before ctx held result supported

end Primitive
/-- The actual Server request journal executes its original Get/Put boundary before every primitive, including root requests whose recorded extension is empty. -/
noncomputable def journal (request : RegistrationAgreementExecutor.Request) : ServiceM n source P KemSK Unit := do
  let before ← getNative
  putNative {before with server := {before.server with world :=
    {before.server.world with requests := before.server.world.requests ++ RegistrationWorldAgreement.recorded request}}}

/-- Exact request journaling retains the full reached Word and original current masks, with no oracle query or passive-record marker change. -/
theorem journal_run (request : RegistrationAgreementExecutor.Request) (before : State n source P KemSK) :
    (journal request).run before =
      let current := maskNative before.1.1
      pure ((), ((maskNative {current with server := {current.server with world :=
        {current.server.world with requests := current.server.world.requests ++ RegistrationWorldAgreement.recorded request}}},
          before.1.2), before.2)) := by
  simp only [journal, StateT.run_bind, get_native_run, pure_bind, put_native_run]

/-- The original Server request journal is restored with the complete original Word and unchanged CTX, without an invariant, body or frame premise. -/
theorem journal_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((journal request).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH request).run
            (projectState key ctx.2.cache before)) := by
  rw [journal_run]
  simp only [simulateQ_pure, StateT.run_pure, map_pure,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, pure_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run]
  rfl

/-- Actual request journaling derives the full post-prefix internally and retains every historical own cut while applying only its original current masks. -/
theorem journal_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (request : RegistrationAgreementExecutor.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (Unit × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((journal request).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [journal_run] at supported
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  let current : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have currentHeld : PrefixInv key ctx current := BuildPreservation.mask_word_prefix key ctx before held
  let updated : State n source P KemSK :=
    (({current.1.1 with server := {current.1.1.server with world :=
      {current.1.1.server.world with requests := current.1.1.server.world.requests ++ RegistrationWorldAgreement.recorded request}}},
        current.1.2), current.2)
  have updatedHeld : PrefixInv key ctx updated := currentHeld
  exact BuildPreservation.mask_word_prefix key ctx updated updatedHeld

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.finishNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.primitiveOtherH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive includes [
  BeaconcryptCore.Computational.RegistrationNativeKemBackend.serverOther,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.auxiliary_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative,
  BeaconcryptCore.Computational.RegistrationWorldAgreement.recorded]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]
