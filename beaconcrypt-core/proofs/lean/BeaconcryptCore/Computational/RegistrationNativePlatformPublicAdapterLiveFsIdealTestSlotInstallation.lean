-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords

/-! The original initializer and guarded installation carry the selected root's actual directional kernel into the client/native association. Original vacancy and readiness failures retain their complete poststates; local constructor inputs are supplied by the actual Build and Finish controllers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore (KernelAt)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The selected constructor requires the exact role-dependent sending lineage; ordinary roots impose no selected-cell condition. -/
def RootKernel (handle : CellService.Handle) (direction : Direction) (current : Kernel) : Prop :=
  handle = .root → KernelAt direction current

/-- The complete actual Server schedule retains native storage and internally associates every successful pending kernel with its actual reference root. -/
theorem schedule_fields (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (request : InitialSpec.Domain)
    (before : State n source P KemSK)
    (result : InitialSpec.Range request × State n source P KemSK)
    (reached : result ∈ support ((serverSchedule kdf request).run before)) :
    SameKernels result.2.1.1 before.1.1 ∧ ∀ pending, result.1 = ok (.Ok pending) →
      RootKernel (before.1.1.roots request.1) .serverToBeacon pending.kernel := by
  simp only [serverSchedule, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨first, markFirst, second, markSecond, root, got, prepared, born, returned⟩ := reached
  simp only [recordKind, StateT.run, support_pure, Set.mem_singleton_iff] at markFirst
  subst first
  simp only [recordKind, StateT.run, support_pure, Set.mem_singleton_iff] at markSecond
  subst second
  simp only [referenceHandle, StateT.run, support_pure, Set.mem_singleton_iff] at got
  subst root
  simp only [StateT.run_lift] at born
  rw [mem_support_bind_iff] at born
  obtain ⟨actual, called, fromActual⟩ := born
  simp only [support_pure, Set.mem_singleton_iff] at fromActual
  subst prepared
  cases actual with
  | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      constructor
      · exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
      · intro pending successful
        cases successful
  | some value =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst result
      constructor
      · exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
      · intro pending successful
        have same := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel request.2 value pending successful
        have paired : value = (ok pending.kernel, value.2) := Prod.ext same rfl
        rw [paired] at called
        intro selectedRoot
        change before.1.1.roots request.1 = .root at selectedRoot
        change some (ok pending.kernel, value.2) ∈ support
          (simulateQ cellQueries (prepareBirth kdf false (before.1.1.roots request.1))) at called
        rw [selectedRoot] at called
        exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.birth_at kdf false pending.kernel value.2 called

open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (KernelNext)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)

/-- Fresh installation preserves every previously installed public kernel and its directional alignment. -/
def ExistingKernels (after before : Native n source P) : Prop :=
  ∀ owner current, kernel owner before = some current →
    ∃ later, kernel owner after = some later ∧ KernelNext later current

/-- Unchanged actual native tables supply the old-kernel relation directly. -/
theorem existing_same (after before : Native n source P) (kept : SameKernels after before) : ExistingKernels after before := by
  intro owner current present
  exact ⟨current, (kept.2.1 owner).trans present, fun _ aligned => aligned⟩

/-- Actual old-kernel preservation transports every live selected-root client entry. -/
theorem coherent_existing (client : StateG CellService.Handle source KemSK) (native afterNative : Native n source P)
    (held : Coherent client native) (next : ExistingKernels afterNative native) : Coherent client afterNative := by
  intro owner info origin selected
  obtain ⟨current, present, aligned⟩ := held owner info origin selected
  obtain ⟨later, located, linked⟩ := next owner current present
  exact ⟨later, located, linked _ aligned⟩

/-- A new client root-table write checks its actual installed kernel while retaining all unrelated live entries. -/
theorem coherent_update (client : StateG CellService.Handle source KemSK) (native : Native n source P)
    (held : Coherent client native) (owner : RecordOwner)
    (info : Option (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle))
    (inserted : ∀ value, info = some value → value.root = .root →
      ∃ current, kernel owner native = some current ∧
        KernelAt (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.ownerDirection owner) current) :
    Coherent {client with roots := Function.update client.roots owner info} native := by
  intro other value origin selected
  change Function.update client.roots owner info other = some value at origin
  by_cases same : other = owner
  · subst other
    simp at origin
    exact inserted value origin selected
  · rw [Function.update_of_ne same] at origin
    exact held other value origin selected

/-- The guarded Server installer never replaces an existing kernel, including every refused attempt. -/
theorem server_existing (keyId : U64) (binding : PeerBinding) (current : Kernel) (before : State n source P KemSK) :
    ExistingKernels (replaceRecord (installServerKernel keyId binding current before.1.1.server.world.world).2 before).1.1 before.1.1 := by
  cases stored : before.1.1.server.world.world.server with
  | none =>
      simp only [installServerKernel, chargeKind, stored]
      intro owner old present
      refine ⟨old, ?_, fun _ aligned => aligned⟩
      simpa only [kernel, replaceRecord, stored] using present
  | some original =>
      by_cases vacant : (original.records.server.peers keyId).isNone = true
      · simp only [installServerKernel, chargeKind, stored, vacant, ite_true]
        intro owner old present
        cases owner with
        | serverPeer identifier =>
            by_cases same : identifier = keyId
            · subst identifier
              have absent : original.records.server.peers keyId = none := Option.isNone_iff_eq_none.mp vacant
              simp only [kernel, stored, Option.bind_some, absent, Option.map_none] at present
              cases present
            · refine ⟨old, ?_, fun _ aligned => aligned⟩
              simpa only [kernel, replaceRecord, stored, Option.bind_some, Function.update_of_ne same] using present
        | beacon index => exact ⟨old, present, fun _ aligned => aligned⟩
      · simp only [installServerKernel, chargeKind, stored, vacant, Bool.false_eq_true, ite_false]
        intro owner old present
        refine ⟨old, ?_, fun _ aligned => aligned⟩
        simpa only [kernel, replaceRecord, stored] using present


/-- A successful guarded Server insertion exposes exactly the supplied kernel at the assigned public key. -/
theorem server_inserted (keyId : U64) (binding : PeerBinding) (current : Kernel) (before : State n source P KemSK)
    (inserted : (installServerKernel keyId binding current before.1.1.server.world.world).1 = true) :
    kernel (.serverPeer keyId) (replaceRecord (installServerKernel keyId binding current before.1.1.server.world.world).2 before).1.1 = some current := by
  cases stored : before.1.1.server.world.world.server with
  | none => simp only [installServerKernel, chargeKind, stored, Bool.false_eq_true] at inserted
  | some original =>
      by_cases vacant : (original.records.server.peers keyId).isNone = true
      · simp [installServerKernel, chargeKind, stored, vacant, kernel, replaceRecord]
      · simp only [installServerKernel, chargeKind, stored, vacant, Bool.false_eq_true, ite_false] at inserted

/-- The actual typed installation callback preserves every old public kernel for every returned Boolean. -/
theorem server_word_existing (keyId : U64) (binding : PeerBinding) (current : Kernel) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((installKernelWord keyId binding current).run before)) :
    ExistingKernels result.2.1.1 before.1.1 := by
  change result ∈ support (pure ((installServerKernel keyId binding current before.1.1.server.world.world).1,
    replaceRecord (installServerKernel keyId binding current before.1.1.server.world.world).2 before)) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact server_existing keyId binding current before

/-- A successful actual typed installation returns the same newly installed kernel. -/
theorem server_word_inserted (keyId : U64) (binding : PeerBinding) (current : Kernel) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((installKernelWord keyId binding current).run before)) (inserted : result.1 = true) :
    kernel (.serverPeer keyId) result.2.1.1 = some current := by
  change result ∈ support (pure ((installServerKernel keyId binding current before.1.1.server.world.world).1,
    replaceRecord (installServerKernel keyId binding current before.1.1.server.world.world).2 before)) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact server_inserted keyId binding current before inserted

/-- Literal successful Server insertion and its client root write preserve the live selected-root association jointly. -/
theorem server_client (keyId : U64) (binding : PeerBinding) (current : Kernel)
    (client : StateG CellService.Handle source KemSK)
    (info : Option (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle))
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (formed : ∀ value, info = some value → RootKernel value.root .serverToBeacon current)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((installKernelWord keyId binding current).run before)) :
    Coherent (if result.1 then {client with roots := Function.update client.roots (.serverPeer keyId) info} else client) result.2.1.1 := by
  have prior := coherent_existing client before.1.1 result.2.1.1 held (server_word_existing keyId binding current before result reached)
  cases flag : result.1 with
  | false => simpa only [flag, Bool.false_eq_true, ite_false] using prior
  | true =>
      simp only [ite_true]
      apply coherent_update client result.2.1.1 prior (.serverPeer keyId) info
      intro value present selected
      exact ⟨current, server_word_inserted keyId binding current before result reached flag, formed value present selected⟩


/-- Actual Beacon readiness identifies precisely the original inactive initSent phase. -/
theorem ready_phase (before : RecordState n) (owner : Nat) (ready : beaconReady before owner = true) :
    before.owners[owner]? = some (.inactive .initSent) := by
  cases found : before.owners[owner]? with
  | none => simp only [beaconReady, found, Bool.false_eq_true] at ready
  | some phase =>
      cases phase with
      | established shell current => simp only [beaconReady, found, Bool.false_eq_true] at ready
      | inactive status => cases status <;> simp_all [beaconReady]

/-- The guarded Beacon installer preserves every old public kernel, including every public alias of the physical owner. -/
theorem beacon_existing (owner : Nat) (shell : BeaconShell) (current : Kernel) (before : State n source P KemSK) :
    ExistingKernels (replaceRecord (installBeaconKernel owner shell current before.1.1.server.world.world).2 before).1.1 before.1.1 := by
  by_cases ready : beaconReady (chargeKind .administrative before.1.1.server.world.world) owner = true
  · have admitted : before.1.1.server.world.world.owners[owner]? = some (.inactive .initSent) :=
      ready_phase (chargeKind .administrative before.1.1.server.world.world) owner ready
    simp only [installBeaconKernel, ready, ite_true]
    intro publicKey old present
    cases publicKey with
    | serverPeer identifier => exact ⟨old, present, fun _ aligned => aligned⟩
    | beacon index =>
        cases route : before.1.1.beacons[index]? with
        | none => simp only [kernel, route, Option.bind_none] at present; cases present
        | some publicOwner =>
            by_cases same : owner = publicOwner.worldOwner
            · simp only [kernel, route, Option.bind_some, ← same, admitted] at present
              cases present
            · refine ⟨old, ?_, fun _ aligned => aligned⟩
              simpa only [kernel, replaceRecord, chargeKind, route, Option.bind_some, List.getElem?_set_ne same] using present
  · simp only [installBeaconKernel, ready, Bool.false_eq_true, ite_false]
    intro publicKey old present
    exact ⟨old, present, fun _ aligned => aligned⟩


/-- A successful Beacon insertion exposes the supplied kernel through every actual public route to that physical owner. -/
theorem beacon_inserted (owner index : Nat) (shell : BeaconShell) (current : Kernel) (before : State n source P KemSK)
    (route : (before.1.1.beacons[index]?).map (·.worldOwner) = some owner)
    (inserted : (installBeaconKernel owner shell current before.1.1.server.world.world).1 = true) :
    kernel (.beacon index) (replaceRecord (installBeaconKernel owner shell current before.1.1.server.world.world).2 before).1.1 = some current := by
  by_cases ready : beaconReady (chargeKind .administrative before.1.1.server.world.world) owner = true
  · have admitted : before.1.1.server.world.world.owners[owner]? = some (.inactive .initSent) :=
      ready_phase (chargeKind .administrative before.1.1.server.world.world) owner ready
    cases found : before.1.1.beacons[index]? with
    | none => simp only [found, Option.map_none] at route; cases route
    | some publicOwner =>
        have same : publicOwner.worldOwner = owner := by simpa only [found, Option.map_some, Option.some.injEq] using route
        simp only [installBeaconKernel, ready, ite_true]
        simp only [kernel, replaceRecord, chargeKind, found, Option.bind_some, same]
        rw [List.getElem?_set_self', admitted]
        simp only [Option.map_eq_map, Option.map_some, Function.const_apply]
  · simp only [installBeaconKernel, ready, Bool.false_eq_true, ite_false] at inserted

/-- The actual typed Beacon installation preserves all old kernels after its original current-only mask. -/
theorem beacon_word_existing (owner : Nat) (shell : BeaconShell) (current : Kernel) (before : State n source P KemSK)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.beaconInstallWord owner shell current).run before)) :
    ExistingKernels result.2.1.1 before.1.1 := by
  dsimp only [Component.BeaconFinish.beaconInstallWord, StateT.run] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact beacon_existing owner shell current before

/-- A successful typed Beacon installation returns the exact new kernel at its original public route. -/
theorem beacon_word_inserted (owner index : Nat) (shell : BeaconShell) (current : Kernel) (before : State n source P KemSK)
    (route : (before.1.1.beacons[index]?).map (·.worldOwner) = some owner)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.beaconInstallWord owner shell current).run before))
    (inserted : result.1 = true) : kernel (.beacon index) result.2.1.1 = some current := by
  dsimp only [Component.BeaconFinish.beaconInstallWord, StateT.run] at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact beacon_inserted owner index shell current before route inserted

/-- Actual successful Beacon insertion and the corresponding client root write preserve the live selected-root association. -/
theorem beacon_client (owner index : Nat) (shell : BeaconShell) (current : Kernel)
    (client : StateG CellService.Handle source KemSK)
    (info : Option (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle))
    (before : State n source P KemSK) (held : Coherent client before.1.1)
    (route : (before.1.1.beacons[index]?).map (·.worldOwner) = some owner)
    (formed : ∀ value, info = some value → RootKernel value.root .beaconToServer current)
    (result : Bool × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.beaconInstallWord owner shell current).run before)) :
    Coherent (if result.1 then {client with roots := Function.update client.roots (.beacon index) info} else client) result.2.1.1 := by
  have prior := coherent_existing client before.1.1 result.2.1.1 held (beacon_word_existing owner shell current before result reached)
  cases flag : result.1 with
  | false => simpa only [flag, Bool.false_eq_true, ite_false] using prior
  | true =>
      simp only [ite_true]
      apply coherent_update client result.2.1.1 prior (.beacon index) info
      intro value present selected
      exact ⟨current, beacon_word_inserted owner index shell current before route result reached flag, formed value present selected⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.RootKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.RootKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.schedule_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.schedule_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ExistingKernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ExistingKernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.existing_same

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_inserted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_inserted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ready_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ready_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_inserted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_inserted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_existing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_inserted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_inserted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.schedule_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.birth_at,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.pending_kernel]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_inserted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.server_word_inserted]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.ready_phase]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_existing]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.beacon_word_inserted]
