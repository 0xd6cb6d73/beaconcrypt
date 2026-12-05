-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerLeaves

/-! Actual Server agreement primitives use the original stateful classical role backend and Early private provider. The same concrete replies preserve complete Word and CTX state, with original callback coin behavior and local-prefix preservation supplied internally for every adaptive continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- The actual Server primitive dispatch retains original classical stateful operands, original routed provider queries and the ordinary absent word reply. -/
noncomputable def kernel :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) (ServiceM n source P KemSK)
  | .inl (.inl query) => primitive setup checks representation seed query
  | .inl (.inr query) => routedKem setup selected pairs publicKey challenge exposed (.inr query)
  | .inr _ => pure .None

/-- Every actual Server primitive restores its complete original Word and unchanged CTX without a caller source, invariant or provider-poststate certificate. -/
theorem kernel_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH
            setup checks representation seed selected pairs publicKey challenge exposed query).run
              (projectState key ctx.2.cache before)) := by
  rcases query with (query | query) | query
  · exact primitive_source setup checks representation seed decode ctxCrypto key crypto world stop direction ordinal query before ctx
  · exact routed_kem_source setup selected pairs publicKey challenge exposed (.inr query)
      decode ctxCrypto key crypto world stop direction ordinal before ctx
  · rfl

/-- Every actual Server primitive result preserves the complete combined prefix, including optional provider poststates, using only its incoming local prefix. -/
theorem kernel_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rcases query with (query | query) | query
  · exact primitive_prefix setup checks representation seed decode ctxCrypto key crypto world stop direction ordinal
      query before ctx held result supported
  · exact routed_kem_prefix setup selected pairs publicKey challenge exposed (.inr query)
      decode ctxCrypto key crypto world stop direction ordinal before ctx held result supported
  · simp only [kernel, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact held

private theorem kernel_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : ServiceM n source P KemSK A) (next : A → ServiceM n source P KemSK B)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Every adaptive actual Server primitive program restores the full original Word and unchanged CTX through its same supported replies, without an incoming source or invariant premise. -/
theorem kernel_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (kernel setup checks representation seed selected pairs publicKey challenge exposed) work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH
            setup checks representation seed selected pairs publicKey challenge exposed) work).run
              (projectState key ctx.2.cache before)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [kernel_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((kernel setup checks representation seed selected pairs publicKey challenge exposed query).run before))).run ctx
      let next : (((RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query ×
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) →
          ProbComp ((A × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH
              setup checks representation seed selected pairs publicKey challenge exposed)
                (continuation actual.1.1)).run actual.1.2)
      have headSource := kernel_source setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal query before ctx
      calc
        _ = ((fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result _supported
          exact ih result.1.1 result.1.2 result.2
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Every actual adaptive Server primitive program internally derives its complete supported post-prefix at each reached continuation. -/
theorem kernel_program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (kernel setup checks representation seed selected pairs publicKey challenge exposed) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact held
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [kernel_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      exact ih head.1.1 head.1.2 head.2
        (kernel_prefix setup checks representation seed selected pairs publicKey challenge exposed
          decode ctxCrypto key crypto world stop direction ordinal query before ctx held head reached) result continued

private def afterJournal (request : RegistrationAgreementExecutor.Request) (before : State n source P KemSK) :
    State n source P KemSK :=
  let current := maskNative before.1.1
  ((maskNative {current with server := {current.server with world :=
    {current.server.world with requests := current.server.world.requests ++ RegistrationWorldAgreement.recorded request}}},
      before.1.2), before.2)

private def nativeAfterJournal (request : RegistrationAgreementExecutor.Request)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH {current with server := {current.server with world :=
    {current.server.world with requests := current.server.world.requests ++ RegistrationWorldAgreement.recorded request}}},
      before.1.2), before.2)

private theorem after_journal_source (key : CtxKey) (cache : CtxRO.QueryCache)
    (request : RegistrationAgreementExecutor.Request) (before : State n source P KemSK) :
    projectState key cache (afterJournal request before) = nativeAfterJournal request (projectState key cache before) := rfl

/-- Ordinary Server driving journals the actual request before running the literal original primitive AST with its reached state. -/
noncomputable def old : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old (ServiceM n source P KemSK) :=
  fun query => do
    journal query.1
    simulateQ (kernel setup checks representation seed selected pairs publicKey challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)

private theorem old_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) :
    (old setup checks representation seed selected pairs publicKey challenge exposed query).run before =
      (simulateQ (kernel setup checks representation seed selected pairs publicKey challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run (afterJournal query.1 before) := by
  simp only [old, StateT.run_bind, journal_run, pure_bind]
  rfl

private theorem native_old_run (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverOldH setup checks representation seed selected pairs
      publicKey challenge exposed query).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH setup checks representation seed
        selected pairs publicKey challenge exposed)
        (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)).run (nativeAfterJournal query.1 before) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverOldH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverRequestH, StateT.run_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run, pure_bind,
    RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run]
  rfl

/-- Actual ordinary Server driving restores the complete original Word and unchanged CTX, keeping the original journal timing and all primitive/provider outcomes without a caller certificate. -/
theorem old_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((old setup checks representation seed selected pairs publicKey challenge exposed query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverOldH setup checks representation seed selected
            pairs publicKey challenge exposed query).run (projectState key ctx.2.cache before)) := by
  rw [old_run, native_old_run]
  simpa only [after_journal_source] using
    kernel_program_source setup checks representation seed selected pairs publicKey challenge exposed
      decode ctxCrypto key crypto world stop direction ordinal
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query) (afterJournal query.1 before) ctx

/-- Every supported ordinary Server callback derives its complete post-prefix internally from the actual original journal and same reached primitive run. -/
theorem old_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((old setup checks representation seed selected pairs publicKey challenge exposed query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  have journalHeld : PrefixInv key ctx (afterJournal query.1 before) :=
    journal_prefix decode ctxCrypto key crypto world stop direction ordinal query.1 before ctx held
      (((), afterJournal query.1 before), ctx) (by
        rw [journal_run]
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
        rfl)
  rw [old_run] at supported
  exact kernel_program_prefix setup checks representation seed selected pairs publicKey challenge exposed
    decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)
      (afterJournal query.1 before) ctx journalHeld result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routedKem]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverKernelH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.primitive_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.routed_kem_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_prefix,
  OracleComp.mem_support_bind_peel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.kernel_program_prefix]
