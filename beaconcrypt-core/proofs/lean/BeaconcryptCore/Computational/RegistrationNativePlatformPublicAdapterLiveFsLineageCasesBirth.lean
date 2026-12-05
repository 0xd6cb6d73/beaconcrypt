-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInitial
import BeaconcryptCore.Computational.RawCtxChainSend
import BeaconcryptCore.Refinement.RatchetStructural
/-! The actual opaque birth and send controllers retain the protocol's complementary counters and directional eager-index offsets. No initialized-floor certificate is supplied by the caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Nonexhausted opaque sending requests the current chain and allocates the next wire sequence, retaining all receive state. -/
theorem send_begin_fields (kernel : KernelH) (context : RawCtxSourceSend.SealContext)
    (notMax : kernel.control.send_sequence ≠ core.num.U64.MAX) :
    ∃ pending, RawCtxChainSend.normalBegin kernel context = .requested pending ∧
      pending.entry = kernel ∧ pending.context = context ∧ pending.request = kernel.send_chain ∧
      pending.sequence.val = kernel.control.send_sequence.val + 1 ∧
      pending.committed_control.receive_sequence = kernel.control.receive_sequence ∧
      pending.committed_control.receive_cache = kernel.control.receive_cache := by
  obtain ⟨advanced, hadvance, hsend, hreceive, hcache, hsequence, hkey⟩ :=
    control.advance_send_ok kernel.control notMax
  let pending : RawCtxChainSend.Kdf ChainH ChainH RatchetMaterial RawCtxSourceSend.SealContext := {
    entry := kernel, context, committed_control := advanced.state, logical := advanced.key,
    sequence := advanced.state.send_sequence, request := kernel.send_chain }
  refine ⟨pending, ?_, rfl, rfl, rfl, hsend, hreceive, hcache⟩
  apply RustM.ok.inj
  rw [← RawCtxChainSend.normalBegin_exact]
  simp [RawCtxChainSend.beginSend, hadvance, hsequence, hkey, control.SendKey.impl.sequence,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U64.Insts.CoreCmpPartialEqU64,
    control.RatchetState.impl.send_sequence, pending]

/-- Both successful birth roles have their original complementary counters and chain order. -/
theorem post_birth_fields (beacon : Bool) (first second : ChainH) :
    ∃ kernel, postBirthH beacon first second = ok kernel ∧
      kernel.send_chain = (if beacon then second else first) ∧
      kernel.receive_chain = (if beacon then first else second) ∧
      kernel.control.send_sequence = (if beacon then 0#u64 else 1#u64) ∧
      kernel.control.receive_sequence = (if beacon then 1#u64 else 0#u64) := by
  cases beacon with
  | false =>
    obtain ⟨kernel, executed, _valid, send, receive, sent, received⟩ :=
      refined.from_counters_valid (Material := RatchetMaterial) 1#u64 0#u64 first second
    exact ⟨kernel, executed, send, receive, sent, received⟩
  | true =>
    obtain ⟨kernel, executed, _valid, send, receive, sent, received⟩ :=
      refined.from_counters_valid (Material := RatchetMaterial) 0#u64 1#u64 second first
    exact ⟨kernel, executed, send, receive, sent, received⟩

/-- The actual selected-root birth consumes Server-to-Beacon cell zero once in either role, leaving the opposite send chain at cell zero. -/
theorem selected_birth_run (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (stop : Direction → Nat) (beacon : Bool) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl source world stop +
      RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins)
      (prepareBirthH source beacon .root) =
    pure (some (postBirthH beacon (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0),
      RawCtxFreshChainCut.concreteMaterial (PqxdhOrderedChainHybrids.material
        (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt source
          (world.start .serverToBeacon) (world.cells .serverToBeacon) 0)))) := by
  rfl

/-- Registration consumes Server-to-Beacon cell zero/wire one. The first ordinary Server send is cell one/wire two; the first Beacon send is cell zero/wire one. -/
theorem directions :
    ∃ server beacon,
      postBirthH false (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0) = ok server ∧
      postBirthH true (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0) = ok beacon ∧
      server.send_chain = (.serverToBeacon, .lineage 1) ∧
      server.control.send_sequence = 1#u64 ∧
      beacon.send_chain = (.beaconToServer, .lineage 0) ∧
      beacon.control.send_sequence = 0#u64 ∧
      (∀ context : RawCtxSourceSend.SealContext, ∃ pending,
        RawCtxChainSend.normalBegin server context = .requested pending ∧
        pending.request = (.serverToBeacon, .lineage 1) ∧ pending.sequence.val = 2) ∧
      (∀ context : RawCtxSourceSend.SealContext, ∃ pending,
        RawCtxChainSend.normalBegin beacon context = .requested pending ∧
        pending.request = (.beaconToServer, .lineage 0) ∧ pending.sequence.val = 1) := by
  obtain ⟨server, hs, ss, _sr, sc, _rc⟩ :=
    post_birth_fields false (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0)
  obtain ⟨beacon, hb, bs, _br, bc, _brc⟩ :=
    post_birth_fields true (.serverToBeacon, .lineage 1) (.beaconToServer, .lineage 0)
  change server.send_chain = (.serverToBeacon, .lineage 1) at ss
  change server.control.send_sequence = 1#u64 at sc
  change beacon.send_chain = (.beaconToServer, .lineage 0) at bs
  change beacon.control.send_sequence = 0#u64 at bc
  refine ⟨server, beacon, hs, hb, ss, sc, bs, bc, ?_, ?_⟩
  · intro context
    obtain ⟨pending, ran, _entry, _context, request, sequence, _receive, _cache⟩ :=
      send_begin_fields server context (by rw [sc]; decide)
    refine ⟨pending, ran, request.trans ss, ?_⟩
    rw [sc] at sequence
    exact sequence.trans (by decide)
  · intro context
    obtain ⟨pending, ran, _entry, _context, request, sequence, _receive, _cache⟩ :=
      send_begin_fields beacon context (by rw [bc]; decide)
    refine ⟨pending, ran, request.trans bs, ?_⟩
    rw [bc] at sequence
    exact sequence.trans (by decide)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.send_begin_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.send_begin_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.post_birth_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.post_birth_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.selected_birth_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.selected_birth_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.directions
