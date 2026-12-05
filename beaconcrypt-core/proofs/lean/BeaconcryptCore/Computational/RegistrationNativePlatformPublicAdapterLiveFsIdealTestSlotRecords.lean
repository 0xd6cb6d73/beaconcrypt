-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects

/-! Concrete record publication carries the same installed owner domain and directional lineage alignment through all send and receive outcomes. The client root table remains tied to actual native kernels; these local relations are discharged by original callbacks, without a final caller invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Records
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore (KernelAt RootsAligned ownerDirection)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata PeerMetadata : Type}

/-- Every selected-root alignment of the entering kernel holds of the returned one. -/
def KernelNext (after before : Kernel) : Prop := ∀ direction, KernelAt direction before → KernelAt direction after

/-- Record drivers preserve the actual optional owner domain as well as its kernel alignment. -/
def OptionalNext (after before : Option Kernel) : Prop :=
  match after, before with
  | some current, some original => KernelNext current original
  | none, none => True
  | _, _ => False

/-- Reflexive optional storage includes the original absent-owner branch. -/
theorem optional_refl (before : Option Kernel) : OptionalNext before before := by
  cases before with
  | none => trivial
  | some current => exact fun _ held => held

/-- Successive actual publications retain the same owner domain and compose alignment. -/
theorem optional_trans (first middle last : Option Kernel)
    (early : OptionalNext middle first) (later : OptionalNext last middle) : OptionalNext last first := by
  cases first <;> cases middle <;> cases last <;> simp only [OptionalNext] at early later ⊢
  intro direction held
  exact later direction (early direction held)

/-- Every selected-root client entry denotes a live native owner with the same directional chain ordinal. -/
def Coherent (client : StateG CellService.Handle source KemSK) (native : Native n source P) : Prop :=
  ∀ owner info, client.roots owner = some info → info.root = .root →
    ∃ current, kernel owner native = some current ∧ KernelAt (ownerDirection owner) current

/-- The actual initial client has no root entries to associate. -/
theorem coherent_initial (native : Native n source P) :
    Coherent (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH (source := source) (KemSK := KemSK)) native := by
  intro owner info found
  cases found

/-- The stronger live association supplies the local conditional root alignment. -/
theorem coherent_aligned (client : StateG CellService.Handle source KemSK) (native : Native n source P)
    (held : Coherent client native) : RootsAligned client native := by
  intro owner info current origin present root
  obtain ⟨actual, located, aligned⟩ := held owner info origin root
  cases Option.some.inj (located.symm.trans present)
  exact aligned

/-- Actual unchanged client roots and optional kernel publication transport the live association. -/
theorem coherent_transport (client afterClient : StateG CellService.Handle source KemSK)
    (native afterNative : Native n source P) (held : Coherent client native)
    (roots : afterClient.roots = client.roots)
    (next : ∀ owner, OptionalNext (kernel owner afterNative) (kernel owner native)) : Coherent afterClient afterNative := by
  intro owner info origin root
  obtain ⟨old, present, aligned⟩ := held owner info (by simpa only [roots] using origin) root
  have linked := next owner
  cases located : kernel owner afterNative with
  | none => simp only [present, located, OptionalNext] at linked
  | some current =>
      have step : KernelNext current old := by simpa only [present, located, OptionalNext] using linked
      exact ⟨current, rfl, step _ aligned⟩

private theorem same_reflexive (native : Native n source P) : SameKernels native native := ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩

private theorem put_peer_next (original : RawCtxGenericRoleStorage.Server Kernel Metadata PeerMetadata)
    (identifier : Std.U64) (peer : RawCtxGenericRoleStorage.Peer Kernel PeerMetadata) (current : Kernel)
    (present : original.peers identifier = some peer) (next : KernelNext current peer.kernel) :
    ∀ other, OptionalNext (((RawCtxGenericServer.putPeer original identifier peer current).peers other).map (·.kernel))
      ((original.peers other).map (·.kernel)) := by
  intro other
  by_cases same : other = identifier
  · subst other
    simpa [RawCtxGenericServer.putPeer, present, OptionalNext] using next
  · simp only [RawCtxGenericServer.putPeer, Function.update_of_ne same]
    exact optional_refl _

/-- The actual stored-AD Server dispatcher preserves every optional peer domain and its directional lineage, jointly with unchanged native kernel storage. -/
theorem server_fields (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (associatedData : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → Std.U64)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (original : RecordServer Metadata PeerMetadata)
    (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxServerMixed.SourceSpec.Range query × RecordServer Metadata PeerMetadata) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((serverRecords reserve associatedData sender route decode query).run original).run past).run before)) :
    (∀ identifier, OptionalNext ((result.1.1.2.server.peers identifier).map (·.kernel))
      ((original.server.peers identifier).map (·.kernel))) ∧ SameKernels result.2.1.1 before.1.1 := by
  cases query with
  | inl request =>
      change result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send
        (ownerHandler reserve) associatedData sender request.1 request.2 original).run past).run before) at reached
      cases selected : original.server.peers request.2 with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, selected,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨fun _ => optional_refl _, same_reflexive _⟩
      | some peer =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.send, selected,
            bind_pure_comp, StateT.run_map, support_map] at reached
          obtain ⟨actual, called, rfl⟩ := reached
          refine ⟨put_peer_next original.server request.2 peer actual.1.1.2.kernel selected ?_, ?_⟩
          · intro direction aligned
            exact (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables reserve (sender original.server.metadata) (fun _ => none)
              (.inl request.1) _ direction aligned past before (same_reflexive _) actual called).1
          · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables reserve (sender original.server.metadata) (fun _ => none)
              (.inl request.1) _ past before (same_reflexive _) actual called
  | inr raw =>
      change result ∈ support (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive
        (ownerHandler reserve) associatedData route decode raw original).run past).run before) at reached
      cases routed : route raw with
      | none =>
          simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨fun _ => optional_refl _, same_reflexive _⟩
      | some identifier =>
          cases selected : original.server.peers identifier with
          | none =>
              simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, selected,
                StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact ⟨fun _ => optional_refl _, same_reflexive _⟩
          | some peer =>
              simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.receive, routed, selected,
                bind_pure_comp, StateT.run_map, support_map] at reached
              obtain ⟨actual, called, rfl⟩ := reached
              refine ⟨put_peer_next original.server identifier peer actual.1.1.2.kernel selected ?_, ?_⟩
              · intro direction aligned
                exact (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables reserve 0#u64 decode (.inr raw)
                  _ direction aligned past before (same_reflexive _) actual called).1
              · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables reserve 0#u64 decode (.inr raw)
                  _ past before (same_reflexive _) actual called

/-- The actual optional kernel in a physical Beacon phase keeps inactive phases absent. -/
def phaseKernel : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel → Option Kernel
  | .inactive _ => none
  | .established _ current => some current

/-- The actual physical Beacon controller preserves phase-kernel presence and alignment, jointly with the same reached native storage. -/
theorem beacon_fields (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (original : RecordBeacon)
    (past : Frames) (before : State n source P KemSK)
    (result : ((RawCtxMixedOwner.SourceSpec.Range query × RecordBeacon) × Frames) × State n source P KemSK)
    (reached : result ∈ support ((((beaconRecords reserve decode query).run original).run past).run before)) :
    OptionalNext (phaseKernel result.1.1.2.1) (phaseKernel original.1) ∧ SameKernels result.2.1.1 before.1.1 := by
  dsimp only [beaconRecords, RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler, StateT.run] at reached
  cases phase : original.1 with
  | inactive status =>
      simp only [phase] at reached
      cases query with
      | inl plaintext =>
          change result ∈ support (pure (((none, original), past), before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨by simp only [phase, phaseKernel, OptionalNext], same_reflexive _⟩
      | inr raw =>
          change result ∈ support (pure (((.None, (.inactive status, original.2 + 1)), past), before) : OracleComp ServiceSpec _) at reached
          simp only [support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact ⟨by simp only [phaseKernel, OptionalNext], same_reflexive _⟩
  | established shell kernel =>
      simp only [phase, bind_pure_comp] at reached
      change result ∈ support ((((fun actual : RawCtxMixedOwner.SourceSpec.Range query × RecordOwner Unit =>
        (actual.1, (.established shell actual.2.kernel, actual.2.rawAttempts))) <$>
        (ownerHandler reserve shell.identityKeyId decode query).run
          (_ : RawCtxChainOwner.State Kernel Unit)).run past).run before) at reached
      simp only [StateT.run_map, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      refine ⟨?_, RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables reserve shell.identityKeyId decode query _ past before (same_reflexive _) actual called⟩
      change KernelNext actual.1.1.2.kernel kernel
      intro direction aligned
      exact (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables reserve shell.identityKeyId decode query _ direction aligned past before
        (same_reflexive _) actual called).1


/-- Actual record steps retain root handles and public routes while advancing only existing kernels. -/
def NativeNext (after before : Native n source P) : Prop :=
  after.roots = before.roots ∧ after.beacons = before.beacons ∧
    ∀ owner, OptionalNext (kernel owner after) (kernel owner before)

/-- Unchanged physical storage supplies the native relation without a lineage assumption. -/
theorem native_same (after before : Native n source P) (kept : SameKernels after before) : NativeNext after before := by
  refine ⟨kept.1, kept.2.2.2.2, ?_⟩
  intro owner
  rw [kept.2.1 owner]
  exact optional_refl _

/-- The actual native relation preserves the live association at every unchanged client entry. -/
theorem coherent_next (client : StateG CellService.Handle source KemSK) (native afterNative : Native n source P)
    (held : Coherent client native) (next : NativeNext afterNative native) : Coherent client afterNative :=
  coherent_transport client client native afterNative held rfl next.2.2

private theorem server_step_run (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK) :
    (serverRecordStep reserve route decode query).run before =
      (match before.1.1.server.world.world.server with
      | none => match query with
          | .inl _ => pure (none, before)
          | .inr _ => pure (.None, before)
      | some current =>
          (fun result => (result.1.1.1, publishServerRecord current.sender result.1.1.2
            (PqxdhDeploymentNative.serverTag query) result.1.2 result.2)) <$>
            (((serverRecords reserve PqxdhRefinement.absBytes (fun _ => current.sender) route decode query).run
              current.records).run []).run before) := rfl

/-- Full physical Server publication preserves the actual peer domain and every existing lineage alignment. -/
theorem server_step_next (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (before : State n source P KemSK)
    (result : RawCtxServerMixed.SourceSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((serverRecordStep reserve route decode query).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  rw [server_step_run] at reached
  cases selected : before.1.1.server.world.world.server with
  | none =>
      cases query <;> simp only [selected, support_pure, Set.mem_singleton_iff] at reached
      all_goals subst result; exact native_same _ _ (same_reflexive _)
  | some original =>
      simp only [selected, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      have fields := server_fields reserve PqxdhRefinement.absBytes (fun _ => original.sender) route decode query
        original.records [] before actual called
      refine ⟨fields.2.1, fields.2.2.2.2.2, ?_⟩
      intro owner
      cases owner with
      | serverPeer identifier =>
          change OptionalNext ((actual.1.1.2.server.peers identifier).map (·.kernel))
            (kernel (.serverPeer identifier) before.1.1)
          simpa only [kernel, selected, Option.bind_some] using fields.1 identifier
      | beacon index =>
          change OptionalNext (kernel (.beacon index) actual.2.1.1) (kernel (.beacon index) before.1.1)
          rw [fields.2.2.1 (.beacon index)]
          exact optional_refl _


private theorem beacon_step_run (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) :
    (beaconRecordStep reserve decode owner query).run before =
      (match before.1.1.server.world.world.owners[owner]? with
      | none => pure (PqxdhDeploymentNative.absent query, before)
      | some phase =>
          (fun result => (result.1.1.1, publishBeaconRecord owner result.1.1.2 result.1.2 result.2)) <$>
            (((beaconRecords reserve decode query).run
              (phase, before.1.1.server.world.world.ownerRaw owner)).run []).run before) := rfl

/-- Actual physical Beacon publication advances every alias of the same installed owner, preserving all other kernels. -/
theorem beacon_step_next (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (decode : RawCtxReceive.FrameDecoder) (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State n source P KemSK) (result : RawCtxMixedOwner.SourceSpec.Range query × State n source P KemSK)
    (reached : result ∈ support ((beaconRecordStep reserve decode owner query).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  rw [beacon_step_run] at reached
  cases selected : before.1.1.server.world.world.owners[owner]? with
  | none =>
      simp only [selected, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact native_same _ _ (same_reflexive _)
  | some phase =>
      simp only [selected, support_map] at reached
      obtain ⟨actual, called, rfl⟩ := reached
      have fields := beacon_fields reserve decode query _ [] before actual called
      refine ⟨fields.2.1, fields.2.2.2.2.2, ?_⟩
      intro publicKey
      cases publicKey with
      | serverPeer identifier =>
          change OptionalNext (kernel (.serverPeer identifier) actual.2.1.1) (kernel (.serverPeer identifier) before.1.1)
          rw [fields.2.2.1 (.serverPeer identifier)]
          exact optional_refl _
      | beacon index =>
          change OptionalNext
            ((actual.2.1.1.beacons[index]?).bind fun publicOwner =>
              match (actual.2.1.1.server.world.world.owners.set owner actual.1.1.2.1)[publicOwner.worldOwner]? with
              | some (.established _ current) => some current
              | _ => none)
            ((before.1.1.beacons[index]?).bind fun publicOwner =>
              match before.1.1.server.world.world.owners[publicOwner.worldOwner]? with
              | some (.established _ current) => some current
              | _ => none)
          rw [fields.2.2.2.2.2, fields.2.2.2.2.1]
          cases route : before.1.1.beacons[index]? with
          | none =>
              simp only [Option.bind_none]
              exact optional_refl _
          | some publicOwner =>
              simp only [Option.bind_some]
              by_cases same : owner = publicOwner.worldOwner
              · subst owner
                rw [List.getElem?_set_self', selected]
                have expose (value : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.Phase Kernel) :
                    (match some value with | some (.established _ current) => some current | _ => none) = phaseKernel value := by
                  cases value <;> rfl
                simpa only [Option.map_eq_map, Option.map_some, Function.const_apply, expose] using fields.1
              · rw [List.getElem?_set_ne same]
                exact optional_refl _


/-- Actual native record relations compose through the same intermediate Word. -/
theorem native_trans (after middle before : Native n source P)
    (early : NativeNext middle before) (later : NativeNext after middle) : NativeNext after before :=
  ⟨later.1.trans early.1, later.2.1.trans early.2.1,
    fun owner => optional_trans _ _ _ (early.2.2 owner) (later.2.2 owner)⟩

open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface

/-- Every actual physical Server or Beacon record branch preserves owner presence and each actual directional chain. -/
private theorem world (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((recordWorldQuery reserve route decode query).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  cases query with
  | inl operation =>
      cases operation with
      | inl request => exact server_step_next reserve route decode (.inl request) before result reached
      | inr raw => exact server_step_next reserve route decode (.inr raw) before result reached
  | inr request =>
      rcases request with ⟨owner, operation⟩
      cases operation with
      | inl plaintext => exact beacon_step_next reserve decode owner (.inl plaintext) before result reached
      | inr raw => exact beacon_step_next reserve decode owner (.inr raw) before result reached

/-- The actual public length guard retains the original refusal and every admitted physical owner relation. -/
private theorem guarded (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((guardedRecordWord reserve route decode query).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  dsimp only [guardedRecordWord, StateT.run] at reached
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (recordShell before.1.1.server.world.world) with
  | none =>
      simp only [refused] at reached
      exact world reserve route decode query before result reached
  | some reply =>
      simp only [refused, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact native_same _ _ (same_reflexive _)

/-- The literal original post-callback Native mask keeps the same actual guarded-record owner relation. -/
private theorem finished (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.finishNative (guardedRecordWord reserve route decode query)).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  dsimp only [Component.finishNative, StateT.run] at reached
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact guarded reserve route decode query before actual called

/-- The complete literal public record route preserves actual owner domains and directional alignment through both masks and all public routes. -/
theorem queries_next (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) (query : RecordQuery)
    (before : State n source P KemSK)
    (result : (RecordSpec .O).Range query × State n source P KemSK)
    (reached : result ∈ support ((recordQueries reserve route decode query).run before)) :
    NativeNext result.2.1.1 before.1.1 := by
  cases query with
  | inl operation => exact finished reserve route decode (.inl operation) before result reached
  | inr request =>
      rcases request with ⟨owner, operation⟩
      cases operation with
      | inl plaintext =>
          simp only [recordQueries, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨current, got, continued⟩ := reached
          have currentNext := native_same _ _
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native before (same_reflexive _) current got).2
          cases selected : current.1.beacons[owner]? with
          | none =>
              simp only [selected] at continued
              subst result
              exact currentNext
          | some beacon =>
              simp only [selected] at continued
              exact native_trans _ _ _ currentNext
                (finished reserve route decode (.inr (beacon.worldOwner, .inl plaintext)) current.2 result continued)
      | inr raw =>
          simp only [recordQueries, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨current, got, continued⟩ := reached
          have currentNext := native_same _ _
            (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native before (same_reflexive _) current got).2
          cases selected : current.1.beacons[owner]? with
          | none =>
              simp only [selected] at continued
              subst result
              exact currentNext
          | some beacon =>
              simp only [selected] at continued
              exact native_trans _ _ _ currentNext
                (finished reserve route decode (.inr (beacon.worldOwner, .inr raw)) current.2 result continued)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.KernelNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.KernelNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.OptionalNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.OptionalNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.optional_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.optional_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.optional_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.optional_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_transport

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.phaseKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.phaseKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.NativeNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.NativeNext

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_step_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_step_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_step_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_step_next

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.queries_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.queries_next

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_kernel_and_tables,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.owner_tables]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_step_next includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.server_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_step_next includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.beacon_fields,
  List.getElem?_set_self']

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_trans includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.optional_trans]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_next includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.coherent_transport]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.queries_next includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.get_native,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.native_trans]
