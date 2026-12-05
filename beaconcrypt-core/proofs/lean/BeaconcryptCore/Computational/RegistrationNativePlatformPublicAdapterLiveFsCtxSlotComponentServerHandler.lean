-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerSide

/-! The complete actual Current interface delegates root and ordinary agreement, replay-aware retention and all side callbacks on the same changing Word and CTX. Source restores the complete native marginal; actual supported preservation separately retains every CTX coordinate. -/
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
variable (reserveRegistration : StateT P ProbComp Bool)

private noncomputable def observeRetain (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

private theorem observe_retain_run (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observeRetain work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

/-- Literal Current dispatch retains the actual root/ordinary driver, replay-aware store and pin/authentication/reservation side callbacks with the same observations and reached states. -/
noncomputable def acceptHandler (rootIndex : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec))
  | .inl (.inl query) => driver setup checks representation seed selected pairs publicKey challenge exposed rootIndex query
  | .inl (.inr ready) => observeRetain (retain ready)
  | .inr query => side setup reserveRegistration query

/-- Every actual Current query restores its complete original native marginal, with concrete callbacks supplied internally and only incoming local Prefix. -/
theorem accept_handler_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
            reserveRegistration rootIndex query).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH setup checks representation seed selected
          pairs publicKey challenge exposed reserveRegistration rootIndex query).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  rcases query with query | query
  · rcases query with query | ready
    · have law := driver_source setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx
      simpa only [Functor.map_map, id_map', acceptHandler,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec,
        OracleSpec.Range, OracleSpec.add_apply_inl] using congrArg (fun work => Prod.fst <$> work) law
    · have law := retain_source decode ctxCrypto key crypto world stop direction ordinal ready before.2 ctx
      have mapped := congrArg (fun actual => (fun result => (result.1.1, (before.1, result.1.2))) <$> actual) law
      simpa only [acceptHandler, observe_retain_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        simulateQ_map, StateT.run_map, Functor.map_map,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec,
        OracleSpec.Range, OracleSpec.add_apply_inl, OracleSpec.add_apply_inr] using mapped
  · exact side_source setup reserveRegistration decode ctxCrypto key crypto world stop direction ordinal query before ctx held

/-- Every actual Current query derives its full reached combined prefix from the same supported driver, retention or side result, without a caller body or poststate condition. -/
theorem accept_handler_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
          reserveRegistration rootIndex query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  rcases query with query | query
  · rcases query with query | ready
    · exact driver_prefix setup checks representation seed selected pairs publicKey challenge exposed
        decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx held result supported
    · simp only [acceptHandler, observe_retain_run, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, reached, resultEq⟩ := supported
      rw [← resultEq]
      exact retain_prefix decode ctxCrypto key crypto world stop direction ordinal ready before.2 ctx held actual reached
  · exact side_prefix setup reserveRegistration decode ctxCrypto key crypto world stop direction ordinal query before ctx held result supported

private theorem accept_program_bind_run {B : Type}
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

private abbrev NativeAcceptResult (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  A × (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectAccept (key : CtxKey)
    (result : (A × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) : NativeAcceptResult n source P KemSK A :=
  (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Every adaptive program over the actual Current interface restores its complete original native marginal, deriving every reached-prefix fact from the same supported callback internally. -/
theorem accept_program_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((simulateQ (acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
            reserveRegistration rootIndex) work).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH setup checks representation seed
          selected pairs publicKey challenge exposed reserveRegistration rootIndex) work).run
            (before.1, projectState key ctx.2.cache before.2)) := by
  induction work using OracleComp.inductionOn generalizing before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [accept_program_bind_run, map_bind]
      let head := (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
            reserveRegistration rootIndex query).run before))).run ctx
      let next : NativeAcceptResult n source P KemSK
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query) →
          ProbComp (NativeAcceptResult n source P KemSK A) := fun actual =>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH setup checks representation seed
            selected pairs publicKey challenge exposed reserveRegistration rootIndex) (continuation actual.1)).run actual.2)
      have headSource : projectAccept key <$> head = _ :=
        accept_handler_source setup checks representation seed selected pairs publicKey challenge exposed reserveRegistration
          decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx held
      calc
        _ = (projectAccept key <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          have post := accept_handler_prefix setup checks representation seed selected pairs publicKey challenge exposed
            reserveRegistration decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx held result supported
          exact ih result.1.1 result.1.2 result.2 post
        _ = _ := by
          rw [headSource]
          simp only [next, StateT.run_bind, simulateQ_bind]

/-- Every supported adaptive Current program derives its complete reached combined prefix through the actual changing callback states, with no caller whole-program certificate. -/
theorem accept_program_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec A)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : (A × (List (Option CellService.Handle) × State n source P KemSK)) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((simulateQ (acceptHandler setup checks representation seed selected pairs publicKey challenge exposed
          reserveRegistration rootIndex) work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  induction work using OracleComp.inductionOn generalizing before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [accept_program_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have post := accept_handler_prefix setup checks representation seed selected pairs publicKey challenge exposed
        reserveRegistration decode ctxCrypto key crypto world stop direction ordinal rootIndex query before ctx held head reached
      exact ih head.1.1 head.1.2 head.2 post result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.acceptHandler excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.acceptHandlerH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.driver_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_source includes [
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.accept_handler_prefix,
  OracleComp.mem_support_bind_peel]
