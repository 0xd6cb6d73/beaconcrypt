-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloor
/-! Native send-chain ordinals follow the original control counters. The root/client coherence predicate is local to the whole-run invariant; concrete query proofs must supply it internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete ratchet.control
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The public owner determines the actual sending direction. -/
def ownerDirection : RecordOwner → Direction
  | .serverPeer _ => .serverToBeacon
  | .beacon _ => .beaconToServer

/-- The original public scope and native owner use the same direction. -/
theorem owner_direction (handle : PqxdhDeploymentInterface.Handle) :
    ownerDirection (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner handle) =
      RegistrationNativePlatformPublicAdapterLiveFsWitness.direction handle := by
  cases handle <;> rfl

/-- A selected-root kernel sends at its literal original control ordinal. -/
def KernelAt (direction : Direction) (kernel : Kernel) : Prop :=
  kernel.send_chain = (direction, .lineage kernel.control.send_sequence.val)

/-- Selected-root client origins agree with the actual current native sender. -/
def RootsAligned (client : StateG CellService.Handle source KemSK) (native : Native n source P) : Prop :=
  ∀ owner info current, client.roots owner = some info → kernel owner native = some current →
    info.root = .root → KernelAt (ownerDirection owner) current

/-- An empty client root table establishes the initial coherence without restricting any native outcome. -/
theorem roots_empty (client : StateG CellService.Handle source KemSK) (native : Native n source P)
    (empty : ∀ owner, client.roots owner = none) : RootsAligned client native := by
  intro owner info current found _ _
  rw [empty owner] at found
  cases found

/-- Actual send admission retains its entry/request and commits exactly the successor control counter. -/
theorem send_admission {Send Receive Material Context : Type}
    (kernel : RefinedRatchet Send Receive Material) (context : Context) :
    (∃ other, RawCtxChainSend.normalBegin kernel context = .exhausted kernel other) ∨
      ∃ pending, RawCtxChainSend.normalBegin kernel context = .requested pending ∧
        pending.entry = kernel ∧ pending.request = kernel.send_chain ∧
        pending.committed_control.send_sequence.val = kernel.control.send_sequence.val + 1 := by
  have begun := RawCtxChainSend.normalBegin_exact kernel context
  generalize RawCtxChainSend.normalBegin kernel context = start at begun ⊢
  unfold RawCtxChainSend.beginSend advance_send at begun
  by_cases top : kernel.control.send_sequence = core.num.U64.MAX
  · rw [ite_eq_left top] at begun
    simp only [SendKey.unavailable, bind_tc_ok, RustM.ok.injEq] at begun
    subst begun
    exact Or.inl ⟨_, rfl⟩
  · rw [ite_eq_right top] at begun
    obtain ⟨next, nextEq, nextVal⟩ := uscalar_add_eq_ok kernel.control.send_sequence 1#u64 (by
      have := kernel.control.send_sequence.hBounds
      simp only [core.num.U64.MAX, U64.rMax] at top
      scalar_tac)
    simp only [nextEq, bind_tc_ok] at begun
    simp only [SendKey.impl.sequence, RatchetState.impl.send_sequence,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
      bind_tc_ok, beq_self_eq_true, ite_true, RustM.ok.injEq] at begun
    subst begun
    exact Or.inr ⟨_, rfl, rfl, rfl, by simpa only [UScalar.ofNatCore_val_eq] using nextVal⟩

/-- Every typed lineage-step reply retains the same direction and successor ordinal. -/
theorem lineage_step (direction : Direction) (position : Nat) (result : ChainH × Slot)
    (reached : result ∈ support (step (direction, .lineage position))) :
    result.1 = (direction, .lineage (position + 1)) := by
  simp only [step, mem_support_bind_iff] at reached
  obtain ⟨value, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  rfl

/-- The original service embedding keeps the same chain coordinate for every actual cell answer. -/
theorem lineage_service_step (direction : Direction) (position : Nat) (result : ChainH × Slot)
    (reached : result ∈ support (simulateQ cellQueries (step (direction, .lineage position)))) :
    result.1 = (direction, .lineage (position + 1)) := by
  simp only [step, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, mem_support_bind_iff] at reached
  obtain ⟨value, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  rfl

/-- The selected-root initializer has the exact original complementary sending ordinals. -/
theorem post_birth_at (beacon : Bool) (current : Kernel)
    (born : postBirth beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0) = ok current) :
    KernelAt (if beacon then .beaconToServer else .serverToBeacon) current := by
  cases beacon with
  | false =>
    obtain ⟨actual, formed, _, sendChain, _, sending, _⟩ :=
      ratchet.refined.from_counters_valid (Material := Slot) 1#u64 0#u64
        (Direction.serverToBeacon, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 1)
        (Direction.beaconToServer, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 0)
    change RefinedRatchet.from_counters Slot 1#u64 0#u64 _ _ = ok current at born
    cases RustM.ok.inj (formed.symm.trans born)
    simp only [KernelAt, sendChain, sending]
    rfl
  | true =>
    obtain ⟨actual, formed, _, sendChain, _, sending, _⟩ :=
      ratchet.refined.from_counters_valid (Material := Slot) 0#u64 1#u64
        (Direction.beaconToServer, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 0)
        (Direction.serverToBeacon, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.Handle.lineage 1)
    change RefinedRatchet.from_counters Slot 0#u64 1#u64 _ _ = ok current at born
    cases RustM.ok.inj (formed.symm.trans born)
    simp only [KernelAt, sendChain, sending]
    rfl

/-- A successful selected-root birth supplies its actual kernel alignment internally. -/
theorem birth_at (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (beacon : Bool)
    (current : Kernel) (material : Slot)
    (reached : some (ok current, material) ∈ support (simulateQ cellQueries (prepareBirth kdf beacon .root))) :
    KernelAt (if beacon then .beaconToServer else .serverToBeacon) current := by
  simp only [prepareBirth, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialChainsH,
    simulateQ_bind, simulateQ_pure, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  have chain := lineage_service_step .serverToBeacon 0 actual called
  simp only [support_pure, Set.mem_singleton_iff] at returned
  have same := Option.some.inj returned
  apply post_birth_at beacon current
  simpa only [chain] using (congrArg Prod.fst same).symm

/-- The actual committed send result preserves alignment when its one KDF reply advances that same chain. -/
theorem ready_at {Context : Type} (direction : Direction)
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot Context) (reply : ChainH × Slot)
    (advance : pending.committed_control.send_sequence.val = pending.entry.control.send_sequence.val + 1)
    (chain : reply.1 = (direction, .lineage (pending.entry.control.send_sequence.val + 1))) :
    KernelAt direction (RawCtxChainSend.ready pending reply).advanced := by
  simp only [KernelAt, RawCtxChainSend.ready]
  rw [advance]
  exact chain

/-- A local typed KDF condition; actual service steps discharge it before any final run law. -/
def StepSuccessor {Context Output State I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH Slot Context Output)
      (StateT State (OracleComp base))) : Prop :=
  ∀ direction position before result,
    result ∈ support ((implementation (.inl (direction, .lineage position))).run before) →
    result.1.1 = (direction, .lineage (position + 1))

/-- Every interpreted original send retains the aligned kernel, including exhaustion and arbitrary optional seal outcomes. -/
theorem send_at {Context Output State I : Type} {base : OracleSpec I}
    (implementation : QueryImpl (RawCtxChainSend.SendSpec ChainH ChainH Slot Context Output)
      (StateT State (OracleComp base))) (good : StepSuccessor implementation)
    (direction : Direction) (entry : Kernel) (context : Context) (held : KernelAt direction entry)
    (before : State) (result : (Kernel × Option Output) × State)
    (reached : result ∈ support ((simulateQ implementation (RawCtxChainSend.execute entry context)).run before)) :
    KernelAt direction result.1.1 := by
  rcases send_admission entry context with ⟨other, exhausted⟩ | ⟨pending, requested, same, request, advanced⟩
  · simp only [RawCtxChainSend.execute, exhausted, RawCtxChainSend.program, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact held
  · simp only [RawCtxChainSend.execute, requested, RawCtxChainSend.program,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff] at reached
    obtain ⟨stepped, called, sealed, _, returned⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at returned
    subst result
    apply ready_at direction pending stepped.1 (by simpa only [same] using advanced)
    have next := good direction entry.control.send_sequence.val before stepped
    rw [request, held] at called
    simpa only [same] using next called

/-- The selected-site fields are exactly the immutable snapshot data, with no reply-success test. -/
def SnapshotAt (direction : Direction) (position : Nat)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot CellService.Handle) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsWitness.direction snapshot.scope.handle = direction ∧
    snapshot.depth = some position ∧ snapshot.origin.map (fun info => info.root) = some .root

/-- The selected-site predicate on the literal first captured snapshot. -/
def HeadAt (direction : Direction) (position : Nat)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot CellService.Handle)) : Prop :=
  ∃ snapshot, snapshots.head? = some snapshot ∧ SnapshotAt direction position snapshot

/-- Any successful selected-root public selection uses precisely those stored head fields. -/
theorem selection_head {A : Type} (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (value : A × RegistrationNativeLedger.State) (client : StateG CellService.Handle source KemSK)
    (selected : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.Selection budget CellService.Handle)
    (found : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH crypto budget value client = some selected)
    (root : selected.root = .root) : HeadAt selected.target.direction selected.target.depth.val client.snapshots := by
  obtain ⟨snapshot, head, info, origin, _kind, sameRoot, _direction⟩ :=
    RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_data crypto budget value client selected found
  have atHead : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitness.select budget value
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.asView crypto value.2.ledger.transcript snapshot) =
        some selected := by
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH, head, Option.bind_some] using found
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position budget value _ selected atHead
  refine ⟨snapshot, head, fields.2, fields.1, ?_⟩
  simp only [origin, Option.map_some]
  exact congrArg some (sameRoot.symm.trans root)

/-- Original eligibility and position imply the stored selected-site head predicate. -/
theorem eligible_head {A : Type} (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (direction : Direction) (position : Nat) (result : A × StateG CellService.Handle source KemSK)
    (accepted : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok crypto budget filter guess target winning result = true)
    (located : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position crypto budget result = some (direction, position)) :
    HeadAt direction position result.2.snapshots := by
  cases found : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH crypto budget
      (result.1, result.2.ledger) result.2 with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position, found, Option.map_none] at located
    cases located
  | some selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.ok, found] at accepted
    have root : selected.root = .root := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
    have place : (selected.target.direction, selected.target.depth.val) = (direction, position) := by
      exact Option.some.inj (by simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.RecordEvent.position,
        found, Option.map_some] using located)
    have held := selection_head crypto budget (result.1, result.2.ledger) result.2 selected found root
    rcases Prod.mk.inj place with ⟨rfl, rfl⟩
    exact held

/-- Later appended snapshots never change the actual captured head. -/
theorem head_at_append (direction : Direction) (position : Nat)
    (before later : List (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot CellService.Handle))
    (nonempty : before ≠ []) : HeadAt direction position (before ++ later) ↔ HeadAt direction position before := by
  cases before with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => rfl

/-- The actual new snapshot reads an aligned kernel and its exact original control depth. -/
theorem capture_kernel (client : StateG CellService.Handle source KemSK) (native : Native n source P)
    (held : RootsAligned client native)
    (scope : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle)
    (current : Kernel)
    (origin : client.roots (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) = some info)
    (root : info.root = .root)
    (present : kernel (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner scope.handle) native = some current) :
    KernelAt (RegistrationNativePlatformPublicAdapterLiveFsWitness.direction scope.handle) current ∧
      (view native).depth scope = some current.control.send_sequence.val := by
  constructor
  · have linked := held _ info current origin present root
    simpa only [owner_direction] using linked
  · simp only [view, present, Option.map_some]

/-- Equal root/kernel getters transport the local coherence through the actual unchanged storage fields. -/
theorem roots_transport (client afterClient : StateG CellService.Handle source KemSK) (native afterNative : Native n source P)
    (held : RootsAligned client native) (roots : afterClient.roots = client.roots)
    (kernels : ∀ owner, kernel owner afterNative = kernel owner native) : RootsAligned afterClient afterNative := by
  intro owner info current origin present root
  apply held owner info current
  · simpa only [roots] using origin
  · simpa only [kernels owner] using present
  · exact root

/-- A single actual root-table/owner update preserves all unrelated senders and checks the new one locally. -/
theorem roots_update (client : StateG CellService.Handle source KemSK) (native afterNative : Native n source P)
    (held : RootsAligned client native) (owner : RecordOwner)
    (info : Option (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info CellService.Handle))
    (other : ∀ key, key ≠ owner → kernel key afterNative = kernel key native)
    (installed : ∀ value current, info = some value → kernel owner afterNative = some current →
      value.root = .root → KernelAt (ownerDirection owner) current) :
    RootsAligned {client with roots := Function.update client.roots owner info} afterNative := by
  intro key value current origin present root
  change Function.update client.roots owner info key = some value at origin
  by_cases same : key = owner
  · subst key
    simp at origin
    exact installed value current origin present root
  · rw [Function.update_of_ne same] at origin
    exact held key value current origin ((other key same).symm.trans present) root

/-- The selected constructor occurs at exactly the chosen direction and ordinal, independently of byte aliases. -/
theorem slot_hidden_iff (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (direction lineage : Direction) (target index : Nat) :
    (∃ nonce, slotAt kdf world direction target lineage index = Slot.hidden nonce) ↔
      lineage = direction ∧ index = target := by
  by_cases same : lineage = direction <;> by_cases position : index = target <;>
    simp [slotAt, RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt, same, position]

/-- Every other constructor position remains known, including equal-valued material. -/
theorem slot_known_iff (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (direction lineage : Direction) (target index : Nat) :
    (∃ material, slotAt kdf world direction target lineage index = Slot.known material) ↔
      ¬ (lineage = direction ∧ index = target) := by
  by_cases same : lineage = direction <;> by_cases position : index = target <;>
    simp [slotAt, RegistrationNativePlatformPublicAdapterLiveFsCtxCell.slotAt, same, position]

#guard_full_output_values ownerDirection includes [Direction.serverToBeacon, Direction.beaconToServer]
#guard_full_output_values send_admission includes [RawCtxChainSend.normalBegin_exact, uscalar_add_eq_ok]
#guard_full_output_values lineage_service_step includes [step]
#guard_full_output_values post_birth_at includes [ratchet.refined.from_counters_valid]
#guard_full_output_values birth_at includes [post_birth_at, lineage_service_step]
#guard_full_output_values send_at includes [send_admission, ready_at]
#guard_full_output_values selection_head includes [RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selection_data, RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore.select_position]
#guard_full_output_values eligible_head includes [selection_head]
#guard_full_output_values capture_kernel includes [owner_direction]
#guard_full_output_values roots_update includes [Function.update_of_ne]
#guard_full_output_values slot_hidden_iff includes [slotAt]
#guard_full_output_values slot_known_iff includes [slotAt]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.slot_hidden_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slot_hidden_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.slot_known_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slot_known_iff
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.SnapshotAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms SnapshotAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.HeadAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms HeadAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.selection_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms selection_head
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.eligible_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eligible_head
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.head_at_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms head_at_append
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.capture_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms capture_kernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.roots_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms roots_transport
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.roots_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms roots_update
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.ownerDirection' does not depend on any axioms -/
#guard_msgs in
#print axioms ownerDirection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.owner_direction' does not depend on any axioms -/
#guard_msgs in
#print axioms owner_direction
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.KernelAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms KernelAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.RootsAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms RootsAligned
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.roots_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms roots_empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.send_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms send_admission
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.lineage_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lineage_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.lineage_service_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lineage_service_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.post_birth_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms post_birth_at
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.birth_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms birth_at
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.ready_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ready_at
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.StepSuccessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms StepSuccessor
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore.send_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms send_at
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotCore
