-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTraceLift
import BeaconcryptCore.Computational.RawCtxProtocolReveals
import BeaconcryptCore.Refinement.RatchetAccessors
/-! Narrow reads of actual currently returned public-adapter objects. Missing or disposed fields reject; no historical private pool is searched. The reply contains one selected secret, never the source Store, RNG, journal, or platform backend. This operational interface asserts no confidentiality theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceRuntime (M Objects run)
open RegistrationNativePlatformPublicAdapterStore (Store)
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

def kernel (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R) :
    Option ratchet.concrete.ConcreteRatchetKernel :=
  match owner with
  | .serverPeer identifier => (views.peer objects.server.known_ids identifier).bind fun remote =>
      remote.peer.ratchet.refined.kernel
  | .beacon index => (objects.beacons index).bind fun beacon =>
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel beacon.state

noncomputable def read (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request) (objects : Objects R) : Option (Secret source KemSK) :=
  match request with
  | .identity .server => some (.identity (view.edSecret (platform.arcView objects.server.identity).identity_key.secret_key))
  | .identity (.beacon index) => (objects.beacons index).map fun beacon => .identity (view.edSecret beacon.identity_key.secret_key)
  | .mldsa .server => some (.mldsa (view.mldsa (platform.arcView objects.server.identity).mldsa_identity).secret)
  | .mldsa (.beacon _) => none
  | .beacon index field => (objects.beacons index).bind fun beacon => beaconSecret view field beacon.state
  | .tokenRoot session => (objects.tokens session).map fun token => .chain token.registration.agreement.root
  | .tokenInput session => (objects.tokens session).map fun token => .rootInput token.registration.agreement.pending.root_key_input
  | .sendChain owner => (kernel views owner objects).map fun current => .chain current.refined.send_chain
  | .receiveChain owner => (kernel views owner objects).map fun current => .chain current.refined.receive_chain
  | .skipped owner sequence => (kernel views owner objects).bind fun current =>
      match RawCtxProtocolReveals.skippedKey current sequence with
      | .None => none
      | .Some value => some (.material value)

/-- The removed Beacon ML secret cannot be read, even for a present owner. -/
theorem beacon_mldsa_refused (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (index : Nat) :
    read view views (.mldsa (.beacon index)) objects = none := rfl

/-- A live read leaves every physical source coordinate unchanged; only its chronological analysis history advances. -/
noncomputable def operation (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request) : M n KemSK R (P × History source KemSK) (Option (Secret source KemSK)) :=
  fun objects => ⟨fun backend =>
    let reply := read view views request objects
    pure (.ok (reply, objects), backend.1, backend.2.1, note request reply backend.2.2)⟩

theorem read_step (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request)
    (before : Store n KemSK R (P × History source KemSK)) :
    run (operation view views request) before = pure
      (.ok (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        RegistrationNativePlatformPublicAdapterSourceRuntime.objects before),
        before.backend.1, before.backend.2.1,
        note request (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) before.backend.2.2) := rfl

omit platform in
theorem erased_beacon_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (control : pqxdh.BeaconEstablished) (binding : session.SessionBinding)
    (manager : beaconcrypt_public_wrapper.ratchet.RatchetManager) (field : BeaconField) :
    beaconSecret view field (.Established control binding manager) = none := by
  cases field <;> rfl

omit platform in
theorem aborted_beacon_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (control : pqxdh.BeaconAborted) (field : BeaconField) :
    beaconSecret view field (.Aborted control) = none := by
  cases field <;> rfl

theorem missing_beacon (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (index : Nat)
    (missing : objects.beacons index = none) (field : BeaconField) :
    read view views (.beacon index field) objects = none := by
  simp only [read, missing, Option.bind_none]

theorem missing_token (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (session : Nat)
    (missing : objects.tokens session = none) :
    read view views (.tokenRoot session) objects = none ∧ read view views (.tokenInput session) objects = none := by
  simp [read, missing]

/-- Each original callback is executed once, after advancing the analysis call position. -/
noncomputable def ordinary {Q : Type} {spec : OracleSpec Q}
    (sourceImpl : QueryImpl spec (M n KemSK R P)) :
    QueryImpl spec (M n KemSK R (P × History source KemSK)) :=
  fun query => RegistrationNativePlatformPublicAdapterTraceLift.annotate (fun _ => tick) >>=
    fun _ => RegistrationNativePlatformPublicAdapterTraceLift.lift (sourceImpl query)

noncomputable def interpreter {Q : Type} {spec : OracleSpec Q}
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) :
    QueryImpl (spec + Spec source KemSK) (M n KemSK R (P × History source KemSK))
  | .inl query => ordinary sourceImpl query
  | .inr query => operation view views query

/-- No-disclosure clients recover their exact original execution, including all terminal source states. -/
theorem program_no_disclosure {Q A : Type} {spec : OracleSpec Q}
    (sourceImpl : QueryImpl spec (M n KemSK R P)) (work : OracleComp spec A)
    (before : Store n KemSK R (P × History source KemSK)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      run (simulateQ (ordinary sourceImpl) work) before =
      run (simulateQ sourceImpl work) (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterTraceLift.program (ordinary sourceImpl) sourceImpl
    (fun query current => RegistrationNativePlatformPublicAdapterTraceLift.annotate_lift_erase
      (fun _ => tick) (sourceImpl query) current) work before

/-- A consumed token cannot be recovered from any historical primitive/backend state. -/
theorem consumed_token (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (before : Store n KemSK R P) (session : Nat) :
    read view views (.tokenRoot session)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterStore.move before session)) = none ∧
    read view views (.tokenInput session)
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterStore.move before session)) = none := by
  apply missing_token
  exact Function.update_self session none before.tokens

/-- A disclosed skipped key is exactly the extracted guarded lookup of the selected returned kernel. -/
theorem skipped_exact (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel) (sequence : U64)
    (selected : kernel views owner objects = some current) :
    read view views (.skipped owner sequence) objects =
      match RawCtxProtocolReveals.skippedKey current sequence with
      | .None => none
      | .Some value => some (.material value) := by
  simp only [read, selected, Option.bind_some]

/-- The source identity view, rather than public-key lookup, selects the disclosed Beacon secret. -/
theorem beacon_identity_source (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (joint : PqxdhJointIdentity.Primitives)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (objects : Objects R) (index : Nat)
    (stored : beaconcrypt_public_wrapper.beacon.Beacon) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (world : Option PqxdhRecordLiftBeacon.Phase) (found : objects.beacons index = some stored)
    (related : AdapterPublicWrapperState.Beacon view joint pool stored owner world) :
    read view views (.identity (.beacon index)) objects = some (.identity owner.identitySeed) ∧
      read view views (.mldsa (.beacon index)) objects = none := by
  simp [read, found, related.identitySecret]

/-- Server disclosures read the actual shared ServerIdentity, including the current mandatory ML secret. -/
theorem server_identity_source (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (related : AdapterPublicWrapperState.ServerIdentity view (platform.arcView objects.server.identity) created credential) :
    read view views (.identity .server) objects = some (.identity created.seed) ∧
      read view views (.mldsa .server) objects = some (.mldsa credential.secret) := by
  simp [read, related.secret, related.mldsa]

/-- A successful-session address reads exactly the retained source token's two separate secret fields. -/
theorem token_source (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (objects : Objects R) (session : Nat)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (found : objects.tokens session = some token) :
    read view views (.tokenRoot session) objects = some (.chain token.registration.agreement.root) ∧
      read view views (.tokenInput session) objects = some (.rootInput token.registration.agreement.pending.root_key_input) := by
  simp [read, found]

/-- Selected chain reads expose the exact current extracted fields and preserve the caller's owner distinction. -/
theorem chains_source (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel) (selected : kernel views owner objects = some current) :
    read view views (.sendChain owner) objects = some (.chain current.refined.send_chain) ∧
      read view views (.receiveChain owner) objects = some (.chain current.refined.receive_chain) := by
  simp [read, selected]

/-- Repeated reads of unchanged source objects have identical replies even though their history positions differ. -/
theorem repeat_reply (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request) (objects : Objects R)
    (history : History source KemSK) :
    (note request (read view views request objects)
      (note request (read view views request objects) history)).observations =
        history.observations ++ [(history.position, request, read view views request objects),
          (history.position + 1, request, read view views request objects)] := by
  simp only [note, List.append_assoc, List.singleton_append]

/-- Logical reads make no original-source random-byte query; lookup/copy work is not a CPU-time claim. -/
theorem read_uniform (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request)
    (before : Store n KemSK R (P × History source KemSK)) :
    (run (operation view views request) before).IsTotalQueryBound 0 := by
  rw [read_step]
  trivial

omit material platform ed in
/-- Rejected attempts are counted and retain exactly one chronological request/reply entry. -/
theorem note_count (request : Request) (reply : Option (Secret source KemSK)) (history : History source KemSK) :
    (note request reply history).position = history.position + 1 ∧
      (note request reply history).observations.length = history.observations.length + 1 := by
  simp [note]

omit material platform ed in
/-- Later calls cannot remove the already disclosed prefix. -/
theorem note_prefix (request : Request) (reply : Option (Secret source KemSK)) (history : History source KemSK) :
    history.observations.IsPrefix (note request reply history).observations :=
  ⟨[(history.position, request, reply)], rfl⟩

/-- Embedding does not rewrite original command operands or adversarial continuations. -/
theorem embedded_program {Q A : Type} {spec : OracleSpec Q}
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (sourceImpl : QueryImpl spec (M n KemSK R P)) (work : OracleComp spec A) :
    simulateQ (interpreter view views sourceImpl) (simulateQ (embed spec) work) =
      simulateQ (ordinary sourceImpl) work := by
  rw [← QueryImpl.simulateQ_compose]
  apply congrArg (fun handler => simulateQ handler work)
  funext query
  simp only [QueryImpl.apply_compose, embed, simulateQ_spec_query, interpreter]

/-- Absent owners, peers, or kernels reject every record-secret read rather than falling back to another owner. -/
theorem missing_kernel (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R)
    (sequence : U64) (missing : kernel views owner objects = none) :
    read view views (.sendChain owner) objects = none ∧
      read view views (.receiveChain owner) objects = none ∧
      read view views (.skipped owner sequence) objects = none := by
  simp [read, missing]

/-- A mismatched retained slot tag is rejected by the actual extracted skipped-key read. -/
theorem mismatched_skipped_rejected (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (owner : RecordOwner) (objects : Objects R)
    (current : ratchet.concrete.ConcreteRatchetKernel) (selected : kernel views owner objects = some current)
    (slot : U8) (sequence : U64) (cached : ratchet.refined.CachedReceiveKey ratchet.RatchetMaterial)
    (inBounds : slot.val < 50)
    (logical : ratchet.control.lookup_receive_key current.refined.control sequence = .ok (.Some slot))
    (retained : current.refined.receive_slots.val[slot.val]! = .Some cached)
    (different : cached.sequence ≠ sequence) :
    read view views (.skipped owner sequence) objects = none := by
  have rejected := RatchetAccessors.refined_receive_key_mismatched_tag_is_rejected
    current.refined slot sequence cached inBounds logical retained different
  have exactLookup := RawCtxProtocolReveals.skipped_exact current sequence
  rw [rejected] at exactLookup
  have absent : RawCtxProtocolReveals.skippedKey current sequence = .None := (RustM.ok.inj exactLookup).symm
  simp only [read, selected, Option.bind_some, absent]

/-- Erasing read history gives the same deterministic optional reply and unchanged complete physical source state. -/
theorem read_erase (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request)
    (before : Store n KemSK R (P × History source KemSK)) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> run (operation view views request) before =
      run (pure (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)))
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [read_step, map_pure, RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure]
  rfl

/-- An actual disclosed reply remains recorded through every subsequent source outcome, including failure or divergence after erasure of that source field. -/
theorem read_then_source {A : Type} (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (request : Request)
    (next : Option (Secret source KemSK) → M n KemSK R P A)
    (before : Store n KemSK R (P × History source KemSK)) :
    run (operation view views request >>= fun reply => RegistrationNativePlatformPublicAdapterTraceLift.lift (next reply)) before =
      (fun result => (result.1, result.2.1, result.2.2,
        note request (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) before.backend.2.2)) <$>
        run (next (read view views request (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)))
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) := by
  rw [RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, read_step, pure_bind]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.beacon_mldsa_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.beacon_mldsa_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.erased_beacon_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.erased_beacon_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.aborted_beacon_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.aborted_beacon_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_beacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_token
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.program_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.program_no_disclosure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.skipped_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.skipped_exact
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.beacon_identity_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.beacon_identity_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.server_identity_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.server_identity_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.token_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.token_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.chains_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.chains_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.repeat_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.repeat_reply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_uniform
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.note_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.note_count
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.note_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.note_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.embedded_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.embedded_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.missing_kernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.mismatched_skipped_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.mismatched_skipped_rejected
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_erase
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_then_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure.read_then_source
