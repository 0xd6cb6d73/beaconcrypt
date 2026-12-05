-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerKernel

/-! The actual Server root-reference driver preserves its original pre-root journal mask and saved root observations, while ordinary requests retain journal-before-primitive execution. Concrete callbacks restore complete native and CTX states without a source certificate, and actual supported continuations derive their full local prefix internally. -/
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

private noncomputable def observeWord (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

private theorem observe_word_run (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observeWord work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

/-- The literal Server driver masks at the original root journal boundary and otherwise forwards the exact original journaled primitive with the same per-call observations. -/
noncomputable def driver (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec))
  | .inl query => do
      observeWord (journal (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1)))
      rootProgram setup.hmac rootIndex query
  | .inr query => observeWord (old setup checks representation seed selected pairs publicKey challenge exposed query)

private theorem driver_root_run (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex (.inl query)).run before =
      (rootProgram setup.hmac rootIndex query).run
        (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) := by
  simp only [driver, StateT.run_bind, observe_word_run, journal_run, map_pure, pure_bind,
    RegistrationWorldAgreement.recorded, List.append_nil]
  rfl

/-- Every actual Server driver query restores its complete original observed Word and unchanged CTX, preserving all root/literal/absent/ordinary outcomes without an incoming invariant or caller certificate. -/
theorem driver_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH setup checks representation seed selected
            pairs publicKey challenge exposed rootIndex query).run
              (before.1, projectState key ctx.2.cache before.2)) := by
  cases query with
  | inl query =>
      rw [driver_root_run, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run]
      simpa only [projectState, projectWord, mask_native_source,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec,
        OracleSpec.Range, OracleSpec.add_apply_inl] using
        Root.program_source decode ctxCrypto key crypto world stop direction ordinal setup.hmac rootIndex query
          (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) ctx
  | inr query =>
      have law := old_source setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal query before.2 ctx
      have mapped := congrArg (fun actual =>
        (fun result => ((result.1.1, (before.1, result.1.2)), result.2)) <$> actual) law
      simpa only [driver, observe_word_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        simulateQ_map, StateT.run_map, Functor.map_map,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec,
        OracleSpec.Range, OracleSpec.add_apply_inr] using mapped

/-- Actual Server driver support derives its full reached prefix from the same root or ordinary callback, with the pre-root mask applied only to current Native. -/
theorem driver_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  cases query with
  | inl query =>
      rw [driver_root_run] at supported
      exact Root.program_prefix decode ctxCrypto key crypto world stop direction ordinal setup.hmac rootIndex query
        (before.1, ((maskNative before.2.1.1, before.2.1.2), before.2.2)) ctx
        (BuildPreservation.mask_word_prefix key ctx before.2 held) result supported
  | inr query =>
      simp only [driver, observe_word_run, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, reached, rfl⟩ := supported
      exact old_prefix setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal query before.2 ctx held actual reached

private theorem driver_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (next : A → StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) B)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((work >>= next).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal) (work.run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((next result.1.1).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

/-- Every adaptive actual Server root-reference program restores complete native observations, Word and unchanged CTX, with no incoming source or invariant premise. -/
theorem driver_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex) work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH setup checks representation seed
            selected pairs publicKey challenge exposed rootIndex) work).run
              (before.1, projectState key ctx.2.cache before.2)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [driver_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query).run before))).run ctx
      let next : (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
          (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) ×
          (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))) →
          ProbComp ((A × (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) ×
            (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) := fun actual =>
        (fun result => (result, actual.2)) <$>
          simulateQ (CellService.impl crypto world stop + CellService.coins)
            ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH setup checks representation seed
              selected pairs publicKey challenge exposed rootIndex) (continuation actual.1.1)).run actual.1.2)
      have headSource := driver_source setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx
      calc
        _ = ((fun result => ((result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2)), result.2)) <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result _supported
          exact ih result.1.1 result.1.2 result.2
        _ = _ := by
          rw [headSource]
          simp only [next, bind_map_left, StateT.run_bind, simulateQ_bind, map_bind]

/-- Every adaptive Server root-reference continuation internally derives the full reached combined prefix at its same actual supported state. -/
theorem driver_program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : (A × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact held
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [driver_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      exact ih head.1.1 head.1.2 head.2
        (driver_prefix setup checks representation seed selected pairs publicKey challenge exposed decode ctxCrypto key crypto
          world stop direction ordinal rootIndex query before ctx held head reached) result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.journal,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.rootProgram]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverDriverH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Root.program_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.old_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_source,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_prefix,
  OracleComp.mem_support_bind_peel]
