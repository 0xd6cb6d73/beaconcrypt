-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCarrier

/-! The original publication controller supplies its own counted signing, hash, signing-journal and platform-encoder callbacks. Their full actual outcomes preserve the Server floor, and successful publication retains the same pending kernel without a caller callback, source or lineage certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWriters (native_floor)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published published)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

private theorem program_holds {J S B : Type} {spec : OracleSpec J}
    (implementation : QueryImpl spec (StateT S (OracleComp ServiceSpec))) (holds : S → Prop)
    (step : ∀ query before, holds before → ∀ result ∈ support ((implementation query).run before), holds result.2)
    (work : OracleComp spec B) (before : S) (initial : holds before) (result : B × S)
    (reached : result ∈ support ((simulateQ implementation work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure answer =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact initial
  | query_bind query suffix ih =>
      rw [OracleComp.run_simulateQ_query_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (step query before initial middle called) result continued

private theorem rust_origin {B C : Type} (change : B → C)
    (work : RustM (core.result.Result B pqxdh.ServerState)) (result : C)
    (returned : rust change work = ok (.Ok result)) :
    ∃ value, work = ok (.Ok value) ∧ change value = result := by
  cases work with
  | fail error => cases returned
  | div => cases returned
  | ok outcome =>
      cases outcome with
      | Err previous => cases returned
      | Ok value => exact ⟨value, rfl, core.result.Result.Ok.inj (RustM.ok.inj returned)⟩

/-- The actual counted Word sampler retains every reached outcome while changing only primitive accounting. -/
theorem sampled_word (work : ProbComp A) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((sampledWord work).run before)) : ServerFloorH result.2.1.1 := by
  rw [sampledWord, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact (native_floor _).mpr (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor
    work _ ((native_floor _).mp held) actual called)

/-- Literal response hashing keeps its original precharge and the same optional stored Server. -/
theorem response_hash (bytes : Pqxdh.Bytes) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : CtxDigest × State n source P KemSK)
    (reached : result ∈ support ((responseHash bytes).run before)) : ServerFloorH result.2.1.1 := by
  rw [responseHash, world_work_run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact (native_floor _).mpr (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor bytes
    (chargeKind (effectKind (n := n) (.inr (.hash bytes))) before.1.1.server.world.world)
    ((native_floor _).mp held) actual called)

/-- Every actual response-hash or credential-signing callback retains the floor, including its returned-attempt journal. -/
theorem signing_floor (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (before : State n source P KemSK)
    (held : ServerFloorH before.1.1) (result : RegistrationSigningShared.Spec.Range query × State n source P KemSK)
    (reached : result ∈ support ((signing credential query).run before)) : ServerFloorH result.2.1.1 := by
  cases query with
  | hash request => exact response_hash _ before held result reached
  | sign request payload digest =>
      simp only [signing, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨reply, called, stored, recorded, returned⟩ := reached
      have replyFloor := sampled_word _ before held reply called
      simp only [signingReceipt, StateT.run, support_pure, Set.mem_singleton_iff] at recorded
      subst stored
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      exact replyFloor

/-- The actual extracted response encoder supplies every original platform-writer callback floor internally. -/
theorem encode_floor (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (core.option.Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (reached : result ∈ support ((encodeResponse writer view).run before)) : ServerFloorH result.2.1.1 := by
  unfold encodeResponse RegistrationNativePlatformSourceCompletion.encodeWith at reached
  apply program_holds _ (fun state : State n source P KemSK => ServerFloorH state.1.1) ?_ _ before held result reached
  intro query state initial actual called
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform _ state initial actual called

/-- The complete original private publication controller supplies its concrete signing and encoder laws internally. -/
theorem publish_floor (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : Response K) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (core.result.Result (Published K (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Publication.publish credential writer pending).run before)) :
    ServerFloorH result.2.1.1 := by
  rw [← Publication.publish_fold] at reached
  apply program_holds _ (fun state : State n source P KemSK => ServerFloorH state.1.1) ?_ _ before held result reached
  intro query state initial actual called
  cases query with
  | inl request => exact signing_floor credential request state initial actual called
  | inr view => exact encode_floor writer view state initial actual called

/-- Every successful actual publication carries the same response kernel through its original signed and encoded result. -/
theorem publish_kernel (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : Response K) (before : State n source P KemSK)
    (result : RustM (core.result.Result (Published K (alloc.vec.Vec U8)) pqxdh.ServerState) × State n source P KemSK)
    (reached : result ∈ support ((Publication.publish credential writer pending).run before))
    (publication : Published K (alloc.vec.Vec U8)) (successful : result.1 = ok (.Ok publication)) :
    publication.kernel = pending.kernel := by
  rw [Publication.publish, RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program,
    StateT.run_map, support_map] at reached
  obtain ⟨actual, _, rfl⟩ := reached
  obtain ⟨original, _, same⟩ := rust_origin (published pending.kernel) actual.1 publication successful
  exact (congrArg Published.kernel same).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.sampled_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.sampled_word

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.sampled_word includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.sampled_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.hash_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.signing_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.signing_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.signing_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.sampled_word,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.response_hash]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.encode_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.encode_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.encode_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.signing_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.encode_floor]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorPublication.publish_kernel includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.published]
