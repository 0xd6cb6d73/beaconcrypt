-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting
/-! Actual current dynamic record-World callbacks retain registration-root-relative source positions across peer routing, phase publication, writer logging and the common physical platform. Root-origin administrative installation is proved separately from ordinary preservation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
open RawCtxPositionedOwner (Positioned)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting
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

def PositionedWorld (serverOrigins : U64 → RatchetChain × RatchetChain)
    (beaconOrigins : Nat → RatchetChain × RatchetChain) (before : PqxdhRecordLiftWorld.State n) : Prop :=
  (∀ server, before.server = some server → ServerPositioned setup.source serverOrigins server.records.server) ∧
  ∀ owner shell kernel, before.owners[owner]? = some (.established shell kernel) →
    Positioned setup.source.crypto (beaconOrigins owner).1 (beaconOrigins owner).2 kernel

/-- The literal current Server callback retains every installed root-relative stream and all Beacon positions under actual dynamic writing and shared platform effects. -/
theorem server (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxServerMixed.SourceSpec.Range query)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins after := by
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
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
          (PqxdhDeploymentNative.logged
            ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead query).run
              selectedServer.records))).run (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.server setup.source
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT (kdf setup codec reserve)
      PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead serverOrigins query
      selectedServer.records (before.primitive, previous) (invariant.1 selectedServer selected)
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · intro current present
      simp only [PqxdhRecordLiftWorld.produce, Option.some.injEq] at present
      cases present
      exact positioned
    · exact invariant.2

/-- The literal current Beacon callback retains every registered root-relative stream, including source phase guards and exact future/skipped receive publication. -/
theorem beacon (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxMixedOwner.SourceSpec.Range query)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins after := by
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
    have initial : BeaconPositioned setup.source (beaconOrigins owner) ⟨phase, before.ownerRaw owner⟩ := by
      cases phase with
      | inactive _ => trivial
      | established shell kernel => exact invariant.2 owner shell kernel selected
    have positioned := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRouting.beacon setup.source
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT (kdf setup codec reserve)
      codec.frameRead (beaconOrigins owner) query ⟨phase, before.ownerRaw owner⟩ (before.primitive, previous) initial
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · exact invariant.1
    · intro other shell kernel present
      simp only [PqxdhRecordLiftWorld.produce] at present
      by_cases same : other = owner
      · subst other
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, Option.some.injEq] at present
        simpa only [BeaconPositioned, present] using positioned
      · rw [List.getElem?_set_ne (Ne.symm same)] at present
        exact invariant.2 other shell kernel present

/-- A successful actual source Server insertion assigns the locally proved birth origins at its vacant returned handle and preserves every earlier peer and Beacon. -/
theorem install_server (identifier : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : ConcreteRatchetKernel) (origins : RatchetChain × RatchetChain)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (birth : Positioned setup.source.crypto origins.1 origins.2 kernel)
    (installed : (true, after) ∈ support ((PqxdhRecordLiftWorld.installServer identifier binding (.known kernel)).run before)) :
    PositionedWorld setup (Function.update serverOrigins identifier origins) beaconOrigins after := by
  obtain ⟨⟨selectedServer, selected, vacant⟩, _⟩ :=
    PqxdhRecordLiftWorld.installServer_admitted identifier binding (.known kernel) before after installed
  simp [PqxdhRecordLiftWorld.installServer, selected, vacant, PqxdhRecordLiftWorld.Unused,
    PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, StateT.run, pure_apply] at installed
  subst after
  constructor
  · intro actual present
    simp only [Option.some.injEq] at present
    subst actual
    intro other peer stored
    by_cases same : other = identifier
    · subst other
      simp only [Function.update_self, Option.some.injEq] at stored
      subst peer
      simpa only [Function.update_self] using birth
    · dsimp only at stored
      rw [Function.update_of_ne same] at stored
      simpa only [Function.update_of_ne same] using (invariant.1 selectedServer selected other peer stored)
  · exact invariant.2

/-- A successful actual source Beacon insertion installs its locally proved birth origins only at the source initSent slot; all earlier established origins remain unchanged. -/
theorem install_beacon (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell)
    (kernel : ConcreteRatchetKernel) (origins : RatchetChain × RatchetChain)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (birth : Positioned setup.source.crypto origins.1 origins.2 kernel)
    (installed : (true, after) ∈ support ((PqxdhRecordLiftWorld.installBeacon owner shell (.known kernel)).run before)) :
    PositionedWorld setup serverOrigins (Function.update beaconOrigins owner origins) after := by
  have admitted := PqxdhRecordLiftWorld.installBeacon_admitted owner shell (.known kernel) before after installed
  have selected : before.owners[owner]? = some (.inactive .initSent) := admitted.1
  simp [PqxdhRecordLiftWorld.installBeacon, admitted.1, PqxdhRecordLiftWorld.Unused,
    PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, StateT.run, pure_apply] at installed
  subst after
  constructor
  · exact invariant.1
  · intro other actual current present
    by_cases same : other = owner
    · subst other
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, Option.some.injEq] at present
      cases present
      simpa only [Function.update_self] using birth
    · rw [List.getElem?_set_ne (Ne.symm same)] at present
      simpa only [Function.update_of_ne same] using invariant.2 other actual current present

/-- Full current CBOR admission either preserves the entire entry World or executes the same positioned actual Server/Beacon callback. -/
theorem record (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins after := by
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run] at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (CborRecordWorldCursor.worldShell before) with
  | none =>
    rw [refused] at supported
    cases query with
    | inl selected =>
      cases selected with
      | inl pair => exact server setup codec reserve route (.inl pair) serverOrigins beaconOrigins before after previous next reply invariant supported
      | inr bytes => exact server setup codec reserve route (.inr bytes) serverOrigins beaconOrigins before after previous next reply invariant supported
    | inr selected =>
      rcases selected with ⟨owner, query⟩
      cases query with
      | inl plaintext => exact beacon setup codec reserve owner (.inl plaintext) serverOrigins beaconOrigins before after previous next reply invariant supported
      | inr bytes => exact beacon setup codec reserve owner (.inr bytes) serverOrigins beaconOrigins before after previous next reply invariant supported
  | some refusedReply =>
    rw [refused] at supported
    change ((reply, after), next) ∈ support (pure ((refusedReply, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant

noncomputable def records (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (RegistrationNativePlatformOrdinaryWorld.M n P) :=
  fun query => RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))

/-- Every adaptive current-source record schedule retains the same registered roots and exact source material positions in both directions. -/
theorem program (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) A)
    (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P) (reply : A)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : ((reply, after), next) ∈ support
      (((simulateQ (records setup codec reserve route) work).run before).run previous)) :
    PositionedWorld setup serverOrigins beaconOrigins after := by
  induction work using OracleComp.inductionOn generalizing before previous after next reply with
  | pure value =>
    change ((reply, after), next) ∈ support (pure ((value, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | query_bind query cont ih =>
    change ((reply, after), next) ∈ support ((do
      let called ← (((records setup codec reserve route query).run before).run previous)
      ((simulateQ (records setup codec reserve route) (cont called.1.1)).run called.1.2).run called.2) : ProbComp _) at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨called, actual, continued⟩ := supported
    exact ih called.1.1 called.1.2 after called.2 next reply
      (record setup codec reserve route query serverOrigins beaconOrigins before called.1.2 previous called.2 called.1.1 invariant actual)
      continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.install_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.install_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.install_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.install_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld.program
