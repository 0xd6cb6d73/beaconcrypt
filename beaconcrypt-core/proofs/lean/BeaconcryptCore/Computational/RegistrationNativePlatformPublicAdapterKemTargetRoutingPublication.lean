-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryPublicationTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicationBundleKey
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleFieldSupport
/-! Published PQ keys on the actual archival native source. The public designation identifies a target owner by the PQ key carried in that owner's published bundle. This module proves, on the corrected single-runtime native source that the archival KEM world simulates (the packed `RegistrationNativePlatformOrdinaryExperiment.handler` with the concrete source wire and writer), that every successful bundle entry of the complete original ledger decodes to an Init packet whose PQ field carries the stored KEM public key of the owner at the same index in the final roster. The publication receipt is derived from the actual shared-platform publication controller and its successful-serializer readback (`RegistrationNativePlatformPublicationSupport.begin_key`, `RegistrationNativePlatformNativeInitEncoder.encoder`); stateful writer failures, refusals and every non-bundle callback keep earlier receipts because owner metadata is never removed or rewritten (`RegistrationNativePlatformOrdinaryRosterRun.full_prefix`). -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicationSupport (Possible)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeRawAdapter (TypedSpec)

section Generic
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable {Platform E : Type}
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
local notation "encode" => RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := Auxiliary) writer
local notation "pureEncode" => (fun view => core.option.Option.Some (RegistrationNativeSourceWriterReadback.initVector view))

private theorem publication_key (encoding : ∀ view bytes, Possible (encode view) (.ok (.Some bytes)) → pureEncode view = .Some bytes)
    (setup : Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (published : registration.PublishedBeaconInit (alloc.vec.Vec U8))
    (possible : Possible (RegistrationNativePlatformBeaconPublication.begin
      (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
        (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
      encode ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
      (.ok (.Ok published))) :
    ∃ packet, RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire
        (TranscriptAuthParts.absSlice published.encoded) = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  have receipt := RegistrationNativePlatformPublicationSupport.begin_key
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy trusted
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
    encode pureEncode encoding ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published possible
  have retained : RegistrationNativeKemPublication.PublishedKey pureEncode owner.kemPublic published := by
    simpa only [RegistrationNativeBeaconFrontend.inputs, RegistrationNativeBeaconPublication.pq_key] using receipt
  obtain ⟨view, written, payload⟩ := retained
  have bytesEq := Option.some.inj written
  refine ⟨RegistrationNativeWire.initPacket view, ?_, payload⟩
  rw [← bytesEq]
  exact RegistrationNativePlatformPublicationConcrete.decoded view

private theorem publication_reply
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM (RegistrationBeaconInitExecutor.Result (alloc.vec.Vec U8))) (bytes : alloc.vec.Vec U8)
    (possible : Possible (match reply with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok (.Err _) => pure (.ok none)
      | .ok (.Ok finished) => do
          RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
          let _ ← RegistrationNativePlatformGenericBundle.liftLegacy trusted
            (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
          pure (.ok (some finished.encoded)) : RegistrationNativePlatformGenericBundle.M source Auxiliary
            (StateT Platform ProbComp) (RustM (Option (alloc.vec.Vec U8))))
      (.ok (some bytes))) :
    ∃ finished, reply = .ok (.Ok finished) ∧ finished.encoded = bytes := by
  obtain ⟨owners, env, previous, result, supported, returned⟩ := possible
  cases reply with
  | fail error | div =>
    simp only [StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | ok selected => cases selected with
    | Err error =>
      simp only [StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | Ok finished =>
      simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff] at supported
      obtain ⟨phase, _changed, advanced, _marked, literal⟩ := supported
      obtain rfl := eq_of_mem_support_pure _ literal
      exact ⟨finished, rfl, Option.some.inj (RustM.ok.inj returned)⟩

private theorem bundle_key (encoding : ∀ view bytes, Possible (encode view) (.ok (.Some bytes)) → pureEncode view = .Some bytes)
    (setup : Setup base KemSK)
    (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) (StateT Platform ProbComp))
    (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary) (previous : Platform)
    (result : ((RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary) × Platform)
    (bytes : alloc.vec.Vec U8) (returned : result.1.1.1 = .ok (some bytes))
    (supported : result ∈ support ((((RegistrationNativePlatformGenericBundle.bundle trusted setup source encode index).run owners).run env).run previous)) :
    ∃ owner packet, owners[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire (TranscriptAuthParts.absSlice bytes) = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  simp only [RegistrationNativePlatformGenericBundle.bundle, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    cases returned
  | some owner =>
    simp only [found] at supported
    cases phase : owner.phase with
    | initSent _ _ | established _ | aborted _ =>
      simp only [phase, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      cases returned
    | fresh =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨sampled, _sampledCall, published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := publication_reply trusted index owner sampled.1.1.1 published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      obtain ⟨packet, decoded, key⟩ := publication_key writer encoding setup trusted index owner sampled.1.1.1 finished
        ⟨sampled.1.1.2, sampled.1.2, sampled.2, published, called, replyEq⟩
      exact ⟨owner, packet, rfl, encoded ▸ decoded, key⟩
    | freshWithCoins oneTime =>
      simp only [phase, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨published, called, continued⟩ := supported
      obtain ⟨finished, replyEq, encoded⟩ := publication_reply trusted index owner oneTime published.1.1.1 bytes
        ⟨published.1.1.2, published.1.2, published.2, result, (by
          cases valueEq : published.1.1.1 with
          | fail error => simpa only [valueEq] using continued
          | div => simpa only [valueEq] using continued
          | ok outcome => cases outcome <;> simpa only [valueEq] using continued), returned⟩
      obtain ⟨packet, decoded, key⟩ := publication_key writer encoding setup trusted index owner oneTime finished
        ⟨owners, env, previous, published, called, replyEq⟩
      exact ⟨owner, packet, rfl, encoded ▸ decoded, key⟩
end Generic

section BundleKey
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
open RegistrationNativePlatformPackedState (pack)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem vec_success (reply : RustM (Option (alloc.vec.Vec U8))) (bytes : Pqxdh.Bytes)
    (returned : (do let optional ← reply; .ok (optional.map TranscriptAuthParts.absSlice)) = .ok (some bytes)) :
    ∃ vector, reply = .ok (some vector) ∧ TranscriptAuthParts.absSlice vector = bytes := by
  cases reply with
  | fail error | div => cases returned
  | ok optional => cases optional with
    | none => cases returned
    | some vector => exact ⟨vector, rfl, Option.some.inj (RustM.ok.inj returned)⟩

variable (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (reserve : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "concrete" => RegistrationNativePlatformConcreteSource.writer reserve
local notation "nativeWriter" => RegistrationNativePlatformNativeInitEncoder.writer (n := n) (KemSK := KemSK) (source := source) reserve

private theorem native_encoding (view : registration.InitView) (bytes : alloc.vec.Vec U8)
    (possible : Possible
      (RegistrationNativePlatformGenericBundle.encoderWith (source := source) (Auxiliary := RegistrationServerRoleBackend.State) nativeWriter view) (.ok (.Some bytes))) :
    core.option.Option.Some (RegistrationNativeSourceWriterReadback.initVector view) = .Some bytes := by
  obtain ⟨owners, env, before, result, supported, returned⟩ := possible
  exact congrArg core.option.Option.Some
    (RegistrationNativePlatformNativeInitEncoder.encoder reserve view owners env before result supported bytes returned).symm

/-- The literal current native bundle's concrete bytes carry the PQ key stored by its captured owner. -/
theorem native_bundle_key (index : Nat) (before after : Native) (previous next : Platform) (bytes : Pqxdh.Bytes)
    (supported : ((.ok (some bytes), after), next) ∈ support
      (((RegistrationNativePlatformExperiment.bundle coins setup checks representation created source concrete index).run before).run previous)) :
    ∃ owner packet, before.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativePlatformConcreteSource.wire bytes = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  simp only [RegistrationNativePlatformExperiment.bundle, StateT.run, bind_pure_comp, map_apply, support_map] at supported
  obtain ⟨actual, called, equal⟩ := supported
  have returned := congrArg (fun value => value.1.1) equal
  obtain ⟨vector, vectorReply, vectorBytes⟩ := vec_success actual.1.1.1.1 bytes returned
  have packed : (actual.1.1, (actual.1.2, actual.2)) ∈ support
      ((simulateQ (RegistrationNativePlatformNativeBundleFields.handler coins setup checks representation created reserve)
        (((RegistrationNativePlatformGenericBundle.program E setup source index).run before.beacons).run
          (RegistrationWorldAgreementCompiler.erase before.server.world))).run (before, previous)) := by
    unfold RegistrationNativePlatformNativeBundleFields.handler
    rw [← RegistrationNativePlatformPackedState.simulate_pack]
    simp only [pack, StateT.run, support_map]
    exact Set.mem_image_of_mem _ called
  rw [← RegistrationNativePlatformNativeBundleFields.program_source] at packed
  obtain ⟨owner, packet, found, decoded, key⟩ := bundle_key nativeWriter
    (native_encoding (n := n) (KemSK := KemSK) reserve) setup
    (RegistrationNativePlatformNativeBundleFields.trusted coins setup checks representation created) index
    before.beacons (RegistrationWorldAgreementCompiler.erase before.server.world) (before, previous)
    (actual.1.1, (actual.1.2, actual.2)) vector vectorReply packed
  exact ⟨owner, packet, found, vectorBytes ▸ decoded, key⟩
end BundleKey

section Trace
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "typed" => RegistrationNativePlatformOrdinaryKemClientJournal.actual setup checks wire route representation created credential
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "native" => RegistrationNativeRawAdapter.handler canonical typed
open RegistrationNativeOwnerRoster (Prefix)
open RegistrationNativePrekeyPublicationTrace (publication)
open RegistrationNativeOwnerFields (metadata)

/-- Every successful bundle entry of a ledger carries the stored KEM public key of the owner at the same index of a roster. -/
def KeyHolds (ledger : List RegistrationNativeInterface.Entry) (owners : RegistrationNativeBeaconFrontend.State source) : Prop :=
  ∀ entry ∈ ledger, ∀ index raw, publication entry = some (index, raw) →
    ∃ owner packet, owners[index]? = some owner ∧ RegistrationNativeWire.readInit canonical raw = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic

omit primitive in
private theorem transport (ledger : List RegistrationNativeInterface.Entry)
    (before after : RegistrationNativeBeaconFrontend.State source) (prior : KeyHolds ledger before)
    (prefixOwners : Prefix before after) : KeyHolds ledger after := by
  intro entry member index raw published
  obtain ⟨old, packet, found, decoded, key⟩ := prior entry member index raw published
  obtain ⟨current, currentAt, same⟩ := RegistrationNativeOwnerRoster.lookup before after prefixOwners index old found
  have kemKey : current.kemPublic = old.kemPublic := congrArg (fun owner => owner.kemPublic) same
  exact ⟨current, packet, currentAt, decoded, by simpa only [kemKey] using key⟩

omit primitive in
private theorem unpack {X : Type} (work : StateT Native (StateT Platform ProbComp) X)
    (before : Native × Platform) (result : X × (Native × Platform))
    (supported : result ∈ support ((RegistrationNativePlatformPackedState.pack work).run before)) :
    ((result.1, result.2.1), result.2.2) ∈ support ((work.run before.1).run before.2) := by
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact called

private theorem raw_bundle (index : Nat) (raw : Pqxdh.Bytes) (before after : Native × Platform)
    (supported : (some raw, after) ∈ support ((native (.inr (.bundle index))).run before)) :
    ∃ owner packet, before.1.beacons[index]? = some owner ∧ RegistrationNativeWire.readInit canonical raw = some packet ∧
      RegistrationNativeKemTarget.PacketKey packet owner.kemPublic := by
  simp only [RegistrationNativeRawAdapter.handler, QueryImpl.apply_compose, RegistrationNativeRawAdapter.adapter,
    simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
  obtain ⟨⟨reply, reached⟩, called, equal⟩ := supported
  cases actual : reply with
  | fail error | div => simp [actual, RegistrationNativeRawAdapter.resultOption] at equal
  | ok optional =>
    simp only [actual, RegistrationNativeRawAdapter.resultOption, Prod.mk.injEq] at equal
    obtain ⟨rfl, rfl⟩ := equal
    rw [actual] at called
    have original := unpack (RegistrationNativePlatformOrdinaryExperiment.handler setup checks wire route representation created source credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.bundle index))) before (RustM.ok (some raw), reached) called
    exact native_bundle_key RegistrationNativePlatformMldsaProgram.coins setup checks representation created reservePackets
      index before.1 reached.1 before.2 reached.2 raw original

private theorem step_keeps (bounds : PqxdhDeploymentInterface.FreshBounds) (query : RegistrationNativeInterface.FullSpec.Domain)
    (before : RegistrationNativeLedger.State × (Native × Platform)) (prior : KeyHolds before.1.transcript before.2.1.beacons)
    (result : RegistrationNativeInterface.FullSpec.Range query × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support ((RegistrationNativeFullCompiler.handler setup.source.crypto canonical created.server.server.metadata.sender bounds typed query).run before)) :
    KeyHolds result.2.1.transcript result.2.2.1.beacons := by
  have prefixOwners := RegistrationNativePlatformOrdinaryRosterRun.full_prefix setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds query before result supported
  have retained := transport before.1.transcript before.2.1.beacons result.2.2.1.beacons prior prefixOwners
  have trace := RegistrationNativeLedgerJournal.handler_records native setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical)
    created.server.server.metadata.sender bounds query before result supported
  intro entry member index raw published
  rw [trace, List.mem_append, List.mem_singleton] at member
  rcases member with earlier | rfl
  · exact retained entry earlier index raw published
  · cases query with
    | inr secrecy => cases published
    | inl query =>
      rw [RegistrationNativeTargetLedgerCore.run, support_map] at supported
      obtain ⟨⟨reply, after⟩, called, equal⟩ := supported
      cases equal
      cases query with
      | inl coin => cases published
      | inr command => cases command with
        | bundle actualIndex =>
          cases reply with
          | none => cases published
          | some encoded =>
            simp only [publication, Option.some.injEq, Prod.mk.injEq] at published
            obtain ⟨rfl, rfl⟩ := published
            obtain ⟨old, packet, found, decoded, key⟩ := raw_bundle setup checks route representation created credential view failure allocation
              reserveRegistration reservePeer reserveFrame erased helper reservePackets actualIndex encoded before.2 after called
            obtain ⟨current, currentAt, same⟩ := RegistrationNativeOwnerRoster.lookup before.2.1.beacons after.1.beacons prefixOwners actualIndex old found
            have kemKey : current.kemPublic = old.kemPublic := congrArg (fun owner => owner.kemPublic) same
            exact ⟨current, packet, currentAt, decoded, by simpa only [kemKey] using key⟩
        | _ => cases published

/-- On the complete actual archival native full-ledger run with the concrete source wire and writer, every successful bundle entry carries the final retained owner's stored KEM public key, including runs with writer failures, refusals and record traffic. -/
theorem run_keys (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A) (before : Native × Platform)
    (result : A × (RegistrationNativeLedger.State × (Native × Platform)))
    (supported : result ∈ support (RegistrationNativeFullCompiler.run setup.source.crypto canonical created.server.server.metadata.sender bounds typed mode work before)) :
    KeyHolds result.2.1.transcript result.2.2.1.beacons := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativeFullCompiler.handler setup.source.crypto canonical created.server.server.metadata.sender bounds typed)
    (fun current => KeyHolds current.1.transcript current.2.1.beacons)
    (fun query current valid next reached => step_keeps setup checks route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper reservePackets bounds query current valid next reached)
    _ (RegistrationNativeLedger.empty, before) _ result supported
  intro entry member
  cases member
end Trace

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.native_bundle_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.native_bundle_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.KeyHolds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.KeyHolds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.run_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingPublication.run_keys
