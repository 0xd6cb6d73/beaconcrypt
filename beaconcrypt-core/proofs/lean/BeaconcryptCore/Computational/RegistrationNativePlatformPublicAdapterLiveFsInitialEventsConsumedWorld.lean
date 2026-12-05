-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumedBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
/-! Actual current record callbacks preserve the consumed first receive position of established Beacon slots. Server callbacks frame that Beacon property, and public refusal leaves the actual World unchanged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed


variable {n : Nat} {I KemSK Reader Response P E A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

private theorem pure_apply {m : Type → Type} [Monad m] {S X : Type} (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl
private theorem primitive_kdf (request : SymmetricRatchetKdfRequest) (before : PqxdhRecordLiftWorld.Primitive) :
    ∃ after, (PqxdhRecordLiftWorld.primitives setup codec (.inl request)).run before =
      pure (RawCtxSourceHkdf.response setup.source.crypto request, after) := by
  change ∃ after, PqxdhRecordLiftWorld.primitives setup codec (.inl request) before =
    pure (RawCtxSourceHkdf.response setup.source.crypto request, after)
  simp only [PqxdhRecordLiftWorld.primitives, PqxdhDeploymentNative.primitives,
    RawCtxMixedShared.sharedImpl, QueryImpl.apply_compose, RawCtxMixedShared.sharedAdapter,
    simulateQ_spec_query]
  have native : RawCtxSharedPrimitive.nativeImpl setup.source.crypto (RawCtxSourceHkdf.kdfImpl setup.source) (.inl request) =
      (pure (RawCtxSourceHkdf.response setup.source.crypto request) : StateT (RawCtxSharedPrimitive.SharedState Unit) ProbComp _) := rfl
  rw [native, StateT.run_pure, simulateQ_pure, StateT.run_pure, pure_bind]
  exact ⟨_, rfl⟩

private theorem kdf (request : SymmetricRatchetKdfRequest)
    (before : PqxdhRecordLiftWorld.Primitive × P) (reply : RatchetKdfResponse)
    (after : PqxdhRecordLiftWorld.Primitive × P)
    (supported : (reply, after) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT (.inl request)).run before)) :
    reply = RawCtxSourceHkdf.response setup.source.crypto request := by
  change (reply, after) ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    (((RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve) (.inl request)).run before.1).run before.2) at supported
  obtain ⟨stored, primitive⟩ := primitive_kdf setup codec request before.1
  change (reply, after) ∈ support ((fun result => (result.1.1, result.1.2, result.2)) <$>
    (StateT.lift ((PqxdhRecordLiftWorld.primitives setup codec (.inl request)).run before.1) : StateT P ProbComp _).run before.2) at supported
  rw [primitive] at supported
  simp only [StateT.run_lift, pure_bind, map_pure, mem_support_pure_iff] at supported
  exact congrArg Prod.fst supported

private theorem logged_support {S X : Type}
    (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (work : OracleComp RawCtxMixedOwner.NativeSpec X) (before : S)
    (result : (X × List PqxdhDeploymentNative.Frame) × S)
    (supported : result ∈ support ((simulateQ impl (PqxdhDeploymentNative.logged work)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ impl work).run before) := by
  have erased := congrArg (fun program => (simulateQ impl program).run before)
    (PqxdhDeploymentNative.logged_forget work [])
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, support_map]
  exact ⟨result, supported, rfl⟩

/-- Internal physical Beacon invariant; no Server receiver is included. -/
def BeaconWorld (crypto : Pqxdh.Crypto) (before : PqxdhRecordLiftWorld.State n) : Prop :=
  ∀ (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel), before.owners[owner]? = some (.established shell kernel) →
    ∃ sendOrigin receiveOrigin, FirstConsumed crypto sendOrigin receiveOrigin kernel

theorem world_server_zero (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxServerMixed.SourceSpec.Range query)
    (invariant : BeaconWorld setup.source.crypto before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous)) :
    BeaconWorld setup.source.crypto after := by
  cases selected : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
    all_goals change ((reply, after), next) ∈ support (pure ((none, before), previous) : ProbComp _) at supported
    all_goals rw [mem_support_pure_iff] at supported
    all_goals cases supported; exact invariant
  | some selectedServer =>
    simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged
          ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead query).run
            selectedServer.records))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) performed.1.1.2
        { before with server := some { selectedServer with records := performed.1.1.1.2 }, primitive := performed.1.2 }), performed.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨performed, called, same⟩ := supported
    cases same
    exact invariant

theorem world_beacon_zero (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxMixedOwner.SourceSpec.Range query)
    (invariant : BeaconWorld setup.source.crypto before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous)) :
    BeaconWorld setup.source.crypto after := by
  cases selected : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support (pure ((PqxdhDeploymentNative.absent query, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | some phase =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged
          ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) performed.1.1.2
        { before with
          owners := before.owners.set owner performed.1.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts
          primitive := performed.1.2 }), performed.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨performed, called, same⟩ := supported
    cases same
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
          (PqxdhDeploymentNative.logged
            ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))).run
              (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    obtain ⟨origins, initial⟩ : ∃ origins : RatchetChain × RatchetChain,
        BeaconConsumed setup.source origins ⟨phase, before.ownerRaw owner⟩ := by
      cases phase with
      | inactive tag => exact ⟨(RawCtxSelectedChain.unusedChain, RawCtxSelectedChain.unusedChain), trivial⟩
      | established shell kernel =>
        obtain ⟨sendOrigin, receiveOrigin, held⟩ := invariant owner shell kernel selected
        exact ⟨(sendOrigin, receiveOrigin), held⟩
    have positioned := beacon_callback_consumed setup.source
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT (kdf setup codec reserve)
      codec.frameRead origins query ⟨phase, before.ownerRaw owner⟩ (before.primitive, previous) initial
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    intro other shell kernel present
    simp only [PqxdhRecordLiftWorld.produce] at present
    by_cases same : other = owner
    · subst other
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, Option.some.injEq] at present
      exact ⟨origins.1, origins.2, by simpa only [BeaconConsumed, present] using positioned⟩
    · rw [List.getElem?_set_ne (Ne.symm same)] at present
      exact invariant other shell kernel present

theorem world_record_zero (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : BeaconWorld setup.source.crypto before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run before).run previous)) :
    BeaconWorld setup.source.crypto after := by
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run] at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (CborRecordWorldCursor.worldShell before) with
  | none =>
    rw [refused] at supported
    cases query with
    | inl selected =>
      cases selected with
      | inl pair => exact world_server_zero setup codec reserve route (.inl pair) before after previous next reply invariant supported
      | inr bytes => exact world_server_zero setup codec reserve route (.inr bytes) before after previous next reply invariant supported
    | inr selected =>
      rcases selected with ⟨owner, query⟩
      cases query with
      | inl plaintext => exact world_beacon_zero setup codec reserve owner (.inl plaintext) before after previous next reply invariant supported
      | inr bytes => exact world_beacon_zero setup codec reserve owner (.inr bytes) before after previous next reply invariant supported
  | some refusedReply =>
    rw [refused] at supported
    change ((reply, after), next) ∈ support (pure ((refusedReply, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.BeaconWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_server_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_server_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_beacon_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_beacon_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_record_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.world_record_zero
