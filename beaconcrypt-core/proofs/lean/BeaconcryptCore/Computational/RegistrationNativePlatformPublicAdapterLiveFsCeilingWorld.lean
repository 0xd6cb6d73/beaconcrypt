-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld
import BeaconcryptCore.Computational.CborRecordWorldCursor
/-! Upper bounds on sending counters through the actual ordinary record World. A ceiling `c` says that every current Server peer kernel and every established Beacon World kernel has a sending counter of at most `c`. The actual whole-owner send advances its own counter at most once (on empty, exhausted and refused attempts it does not advance at all), and the actual raw receive never changes it (`CborRecordWorldCursor.mixed_cursor`). Consequently one World record callback raises the ceiling by at most one when it is a Server or Beacon send and keeps it when it is a raw receive, through peer routing, phase guards, writer logging and both physical state layers. Exact Server and established-slot inheritance (`LineageOccupancyWorld.Inherited`) keeps every ceiling. These are operational facts of the source, used to show that the finite lineage depth of the live forward-secrecy event never excludes an execution allowed by the adversary's send budget. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld
open RawCtxServerRouting
variable {n : Nat} {I KemSK Reader Response P E A : Type} {base : OracleSpec I}

/-- The ceiling cost of one mixed-owner callback: one for a send attempt, zero for a raw receive. -/
def ownerCost : RawCtxMixedOwner.SourceSpec.Domain → Nat
  | .inl _ => 1
  | .inr _ => 0

/-- One complete actual mixed-owner callback raises its own sending counter by at most its cost. -/
theorem owner {S Metadata : Type} (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (prior : RawCtxWholeOwner.OwnerState Metadata) (before : S)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((RawCtxMixedOwner.ownerImpl sender decode query).run prior)).run before)) :
    result.1.2.owner.kernel.refined.control.send_sequence.val ≤
      prior.owner.kernel.refined.control.send_sequence.val + ownerCost query := by
  have law := CborRecordWorldCursor.mixed_cursor impl sender decode query prior before result supported
  cases query with
  | inl plaintext =>
    rw [law]
    simp only [CborRecordWorldClient.advance, ownerCost]
    split_ifs <;> omega
  | inr bytes =>
    rw [law]
    simp only [ownerCost, Nat.add_zero, le_refl]

/-- Every current peer kernel of a Server has sending counter at most `ceiling`. -/
def ServerCeiling {Metadata PeerMetadata : Type} (ceiling : Nat) (before : Server Metadata PeerMetadata) : Prop :=
  ∀ identifier peer, before.peers identifier = some peer → peer.kernel.refined.control.send_sequence.val ≤ ceiling

private theorem server_mono {Metadata PeerMetadata : Type} (low high : Nat) (ordered : low ≤ high)
    (before : Server Metadata PeerMetadata) (invariant : ServerCeiling low before) : ServerCeiling high before :=
  fun identifier peer found => (invariant identifier peer found).trans ordered

private theorem put {Metadata PeerMetadata : Type} (ceiling : Nat) (before : Server Metadata PeerMetadata)
    (invariant : ServerCeiling ceiling before) (identifier : U64) (peer : Peer PeerMetadata)
    (kernel : ConcreteRatchetKernel) (valid : kernel.refined.control.send_sequence.val ≤ ceiling) :
    ServerCeiling ceiling (putPeer before identifier peer kernel) := by
  intro other current found
  by_cases equal : other = identifier
  · subst other
    have same : current.kernel = kernel := by
      have foundKernel := congrArg (Functor.map Peer.kernel) found
      simpa [putPeer] using foundKernel.symm
    simpa only [same] using valid
  · exact invariant other current ((putPeer_other before identifier other peer kernel equal).symm.trans found)

/-- The ceiling cost of one Server routing callback. -/
def serverCost : RawCtxServerMixed.SourceSpec.Domain → Nat
  | .inl _ => 1
  | .inr _ => 0

private theorem server_send {S Metadata PeerMetadata : Type}
    (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (ceiling : Nat) (plaintext : Pqxdh.Bytes) (identifier : U64)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCeiling ceiling before.server)
    (result : (Option RawCtxSourceSend.Encrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.send associated sender plaintext identifier before)).run primitive)) :
    ServerCeiling (ceiling + 1) result.1.2.server := by
  cases selected : before.server.peers identifier with
  | none =>
    simp only [MldsaServerRouting.send, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact server_mono ceiling (ceiling + 1) (Nat.le_succ ceiling) _ invariant
  | some peer =>
    simp only [MldsaServerRouting.send, selected, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨sent, called, rfl⟩ := supported
    have advanced := owner impl (sender before.server.metadata) (fun _ => none) (.inl plaintext)
      ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩ primitive sent called
    have old := invariant identifier peer selected
    exact put (ceiling + 1) before.server (server_mono ceiling (ceiling + 1) (Nat.le_succ ceiling) _ invariant)
      identifier peer sent.1.2.owner.kernel (by simp only [ownerCost] at advanced; exact advanced.trans (by
        change peer.kernel.refined.control.send_sequence.val + 1 ≤ ceiling + 1
        omega))

private theorem server_receive {S Metadata PeerMetadata : Type}
    (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (associated : PeerMetadata → Pqxdh.Bytes)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (ceiling : Nat) (bytes : Pqxdh.Bytes)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCeiling ceiling before.server)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      (MldsaServerRouting.receive associated route decode bytes before)).run primitive)) :
    ServerCeiling ceiling result.1.2.server := by
  cases routed : route bytes with
  | none =>
    simp only [MldsaServerRouting.receive, routed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    exact invariant
  | some identifier =>
    cases selected : before.server.peers identifier with
    | none =>
      simp only [MldsaServerRouting.receive, routed, selected, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      exact invariant
    | some peer =>
      simp only [MldsaServerRouting.receive, routed, selected, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨opened, called, rfl⟩ := supported
      have kept := owner impl 0#u64 decode (.inr bytes)
        ⟨MldsaServerRouting.selected associated identifier peer, before.rawAttempts⟩ primitive opened called
      have old := invariant identifier peer selected
      exact put ceiling before.server invariant identifier peer opened.1.2.owner.kernel (by
        simp only [ownerCost, Nat.add_zero] at kept
        exact kept.trans old)

/-- One complete actual Server routing callback raises the peer ceiling by at most its cost. -/
theorem server {S Metadata PeerMetadata : Type} (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (ceiling : Nat) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : MldsaServerRouting.ServerState Metadata PeerMetadata) (primitive : S)
    (invariant : ServerCeiling ceiling before.server)
    (result : (RawCtxServerMixed.SourceSpec.Range query × MldsaServerRouting.ServerState Metadata PeerMetadata) × S)
    (supported : result ∈ support ((simulateQ impl
      ((MldsaServerRouting.handler associated sender route decode query).run before)).run primitive)) :
    ServerCeiling (ceiling + serverCost query) result.1.2.server := by
  cases query with
  | inl selected => exact server_send impl associated sender ceiling selected.1 selected.2 before primitive invariant result supported
  | inr bytes => exact server_receive impl associated route decode ceiling bytes before primitive invariant result supported

/-- The established kernel of a Beacon World phase, if any, has sending counter at most `ceiling`. -/
def BeaconCeiling (ceiling : Nat) (before : PqxdhRecordLiftBeacon.State) : Prop :=
  match before.phase with
  | .inactive _ => True
  | .established _ kernel => kernel.refined.control.send_sequence.val ≤ ceiling

/-- The literal phase-guarded Beacon handler raises its own established counter by at most its cost; inactive phases stay inactive. -/
theorem beacon {S : Type} (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (decode : RawCtxReceive.FrameDecoder) (ceiling : Nat)
    (query : RawCtxMixedOwner.SourceSpec.Domain) (before : PqxdhRecordLiftBeacon.State) (primitive : S)
    (invariant : BeaconCeiling ceiling before)
    (result : (RawCtxMixedOwner.SourceSpec.Range query × PqxdhRecordLiftBeacon.State) × S)
    (supported : result ∈ support ((simulateQ impl ((PqxdhRecordLiftBeacon.handler decode query).run before)).run primitive)) :
    BeaconCeiling (ceiling + ownerCost query) result.1.2 := by
  cases phase : before.phase with
  | inactive tag =>
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_pure] at supported
    change result ∈ support (pure (PqxdhRecordLiftBeacon.rejected query before, primitive) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    subst result
    cases query <;> simp [BeaconCeiling, PqxdhRecordLiftBeacon.rejected, phase]
  | established shell kernel =>
    have old : kernel.refined.control.send_sequence.val ≤ ceiling := by
      simpa only [BeaconCeiling, phase] using invariant
    simp only [PqxdhRecordLiftBeacon.handler, StateT.run, phase, simulateQ_bind, simulateQ_pure] at supported
    change result ∈ support ((do
      let updated ← (simulateQ impl ((RawCtxMixedOwner.ownerImpl shell.identityKeyId decode query).run
        ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩,
          before.rawAttempts⟩)).run primitive
      pure ((updated.1.1, (⟨.established shell updated.1.2.owner.kernel, updated.1.2.rawAttempts⟩ : PqxdhRecordLiftBeacon.State)), updated.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨updated, called, rfl⟩ := supported
    have advanced := owner impl shell.identityKeyId decode query
      ⟨⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, ()⟩,
        before.rawAttempts⟩ primitive updated called
    simp only [BeaconCeiling]
    exact advanced.trans (Nat.add_le_add_right old _)

/-- Every current Server peer and every established Beacon World kernel has sending counter at most `ceiling`. -/
def WorldCeiling (ceiling : Nat) (before : PqxdhRecordLiftWorld.State n) : Prop :=
  (∀ server, before.server = some server → ServerCeiling ceiling server.records.server) ∧
    ∀ (owner : Nat) (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : ConcreteRatchetKernel),
      before.owners[owner]? = some (.established shell kernel) → kernel.refined.control.send_sequence.val ≤ ceiling

/-- A World ceiling is also every larger ceiling. -/
theorem mono (low high : Nat) (ordered : low ≤ high) (before : PqxdhRecordLiftWorld.State n)
    (invariant : WorldCeiling low before) : WorldCeiling high before :=
  ⟨fun server present => server_mono low high ordered _ (invariant.1 server present),
    fun owner shell kernel present => (invariant.2 owner shell kernel present).trans ordered⟩

/-- Exact Server and established-slot inheritance keeps every World ceiling. -/
theorem inherited (ceiling : Nat) (before after : PqxdhRecordLiftWorld.State n)
    (kept : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Inherited before after)
    (invariant : WorldCeiling ceiling before) : WorldCeiling ceiling after := by
  constructor
  · intro server found
    rw [kept.1] at found
    exact invariant.1 server found
  · intro owner shell kernel present
    exact invariant.2 owner shell kernel (kept.2 owner shell kernel present)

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

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

private theorem server_step (route : SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (ceiling : Nat) (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxServerMixed.SourceSpec.Range query)
    (invariant : WorldCeiling ceiling before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous)) :
    WorldCeiling (ceiling + serverCost query) after := by
  cases selected : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
    all_goals change ((reply, after), next) ∈ support (pure ((none, before), previous) : ProbComp _) at supported
    all_goals rw [mem_support_pure_iff] at supported
    all_goals cases supported; exact mono _ _ (Nat.le_add_right _ _) _ invariant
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
    have bounded := server (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
      PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead ceiling query
      selectedServer.records (before.primitive, previous) (invariant.1 selectedServer selected)
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · intro current present
      simp only [PqxdhRecordLiftWorld.produce, Option.some.injEq] at present
      cases present
      exact bounded
    · intro owner shell kernel present
      exact (invariant.2 owner shell kernel present).trans (Nat.le_add_right _ _)

private theorem beacon_step (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (ceiling : Nat) (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxMixedOwner.SourceSpec.Range query)
    (invariant : WorldCeiling ceiling before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous)) :
    WorldCeiling (ceiling + ownerCost query) after := by
  cases selected : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support (pure ((PqxdhDeploymentNative.absent query, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact mono _ _ (Nat.le_add_right _ _) _ invariant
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
    have initial : BeaconCeiling ceiling ⟨phase, before.ownerRaw owner⟩ := by
      cases phase with
      | inactive _ => trivial
      | established shell kernel => exact invariant.2 owner shell kernel selected
    have bounded := beacon (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
      codec.frameRead ceiling query ⟨phase, before.ownerRaw owner⟩ (before.primitive, previous) initial
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · intro current present
      simp only [PqxdhRecordLiftWorld.produce] at present
      exact server_mono _ _ (Nat.le_add_right _ _) _ (invariant.1 current present)
    · intro other shell kernel present
      simp only [PqxdhRecordLiftWorld.produce] at present
      by_cases same : other = owner
      · subst other
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, Option.some.injEq] at present
        simpa only [BeaconCeiling, present] using bounded
      · rw [List.getElem?_set_ne (Ne.symm same)] at present
        exact (invariant.2 other shell kernel present).trans (Nat.le_add_right _ _)

/-- The ceiling cost of one World record query: one for a Server or Beacon send, zero for a raw receive. -/
def recordCost : PqxdhRecordLiftInterface.RecordQuery → Nat
  | .inl (.inl _) => 1
  | .inl (.inr _) => 0
  | .inr (_, .inl _) => 1
  | .inr (_, .inr _) => 0

/-- One complete guarded World record callback raises the World ceiling by at most its cost, including CBOR refusal. -/
theorem record (route : SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (ceiling : Nat) (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : WorldCeiling ceiling before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run before).run previous)) :
    WorldCeiling (ceiling + recordCost query) after := by
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run] at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (CborRecordWorldCursor.worldShell before) with
  | none =>
    rw [refused] at supported
    cases query with
    | inl selected =>
      cases selected with
      | inl pair => exact server_step setup codec reserve route (.inl pair) ceiling before after previous next reply invariant supported
      | inr bytes => exact server_step setup codec reserve route (.inr bytes) ceiling before after previous next reply invariant supported
    | inr selected =>
      rcases selected with ⟨owner, query⟩
      cases query with
      | inl plaintext => exact beacon_step setup codec reserve owner (.inl plaintext) ceiling before after previous next reply invariant supported
      | inr bytes => exact beacon_step setup codec reserve owner (.inr bytes) ceiling before after previous next reply invariant supported
  | some refusedReply =>
    rw [refused] at supported
    change ((reply, after), next) ∈ support (pure ((refusedReply, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact mono _ _ (Nat.le_add_right _ _) _ invariant

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.ownerCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.ownerCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.ServerCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.ServerCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.serverCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.serverCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.BeaconCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.BeaconCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.WorldCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.WorldCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.recordCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.recordCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.record
