-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemExecutionDecision
/-! The actual FS first-test witness retains its exact linked registration session and explicit verified KEM key. This source data identifies the selected Accept/public-key branch without prekey GoodAt or root-output matching. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsWitness (Link link)

/-- The literal linkage preserves the tested registration session, its parsed Accept ordinal and that session's exact verified KEM key. -/
theorem fs_link_session (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (keys : List MlKem768PublicKey) (handles : List Nat)
    (handle : PqxdhDeploymentInterface.Handle) (session : Nat) (linked : Link)
    (found : link crypto wire transcript keys handles handle session = some linked) :
    linked.session = session ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session = some linked.accept ∧
      ∃ key, RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
        (RegistrationNativeWire.ledgerCodec wire) transcript session = some key ∧ keys[linked.creation]? = some key := by
  simp only [link, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨accept, acceptFound, key, keyFound, creation, creationFound, rest⟩ := found
  obtain ⟨bound, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp creationFound
  cases handle with
  | peer keyId =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
    obtain ⟨owner, _, rfl⟩ := rest
    exact ⟨rfl, acceptFound, key, keyFound, by simpa [List.getElem?_eq_getElem bound] using hit⟩
  | owner index =>
    change (if handles[index]? = some creation then some {accept := accept, creation := creation, session := session, owner := index} else none) = some linked at rest
    split at rest
    · cases Option.some.inj rest
      exact ⟨rfl, acceptFound, key, keyFound, by simpa [List.getElem?_eq_getElem bound] using hit⟩
    · cases rest

/-- The executable masked client witness selects the very registration session whose verified key is at the selected creation; the Server role uses its recorded birth session and the Beacon role its actual Finish ciphertext linkage. -/
theorem client_link_session {n : Nat} {source : RegistrationNativeMldsa.Source}
    (crypto : Pqxdh.Crypto) (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source)
    (linked : Link)
    (found : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink crypto transcript snapshot = some linked) :
    (match snapshot.scope.handle with
      | .peer _ => snapshot.origin.bind (·.session)
      | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) transcript index) = some linked.session ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) transcript linked.session = some linked.accept ∧
      ∃ key, RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        transcript linked.session = some key ∧
        (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[linked.creation]? = some key := by
  have selectedSession : ∃ session,
      (match snapshot.scope.handle with
        | .peer _ => snapshot.origin.bind (·.session)
        | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) transcript index) = some session ∧
      link crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        transcript (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)
        (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle) snapshot.scope.handle session = some linked :=
    match handleEq : snapshot.scope.handle with
    | .peer keyId => by simpa only [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink,
        handleEq, Option.bind_eq_bind, Option.bind_eq_some_iff] using found
    | .owner index => by simpa only [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink,
        handleEq, Option.bind_eq_bind, Option.bind_eq_some_iff] using found
  exact let ⟨session, chosen, linkedFound⟩ := selectedSession
    let ⟨same, parsed, key, keyFound, created⟩ := fs_link_session crypto
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
      transcript (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)
      (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle) snapshot.scope.handle session linked linkedFound
    ⟨by simpa only [same] using chosen, by simpa only [same] using parsed,
      key, by simpa only [same] using keyFound, created⟩

/-- The actual client witness retains its first tested snapshot, full masked kernel, recorded birth, and exact linked registration; no source invariant or successful-run law is an input. -/
theorem client_witness_spec {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (value : Value × RegistrationNativeLedger.State)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source))
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget value snapshots history = some witness) :
    ∃ snapshot origin current linked, snapshots.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientKernel snapshot = some current ∧
      snapshot.origin = some origin ∧
      RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink crypto.crypto value.2.ledger.transcript snapshot = some linked ∧
      witness.target.session.1.val = linked.accept ∧ witness.target.session.2.val = linked.creation ∧
      witness.target.direction = RegistrationNativePlatformPublicAdapterLiveFsWitness.direction snapshot.scope.handle ∧
      witness.target.depth.val = current.refined.control.send_sequence.val ∧ witness.owner = linked.owner ∧
      witness.tokens = [linked.session] ∧
      witness.blocked = RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf crypto origin.kind origin.root current.refined.control.send_sequence.val ∧
      value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨snapshot, head, current, kernel, origin, originFound, linked, linkFound, rest⟩ := found
  split_ifs at rest with tested depthFits acceptFits creationFits
  cases rest
  exact ⟨snapshot, origin, current, linked, head, kernel, originFound, linkFound,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, tested⟩

/-- The selected FS coordinates refer to the first snapshot's actual registration session and verified key, and the token list names that same session. -/
theorem client_witness_session {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (value : Value × RegistrationNativeLedger.State)
    (snapshots : List (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.ClientSnapshot n source))
    (history : RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK)
    (witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget)
    (found : RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget value snapshots history = some witness) :
    ∃ snapshot session key, snapshots.head? = some snapshot ∧ witness.tokens = [session] ∧
      (match snapshot.scope.handle with
        | .peer _ => snapshot.origin.bind (·.session)
        | .owner index => RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) value.2.ledger.transcript index) = some session ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
        value.2.ledger.transcript session = some witness.target.session.1.val ∧
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        value.2.ledger.transcript session = some key ∧
      (snapshot.opening.beacons.map RegistrationNativeBeaconFrontend.Owner.kemPublic)[witness.target.session.2.val]? = some key := by
  obtain ⟨snapshot, _origin, _current, linked, head, _kernel, _originFound, linkFound,
    accept, creation, _direction, _depth, _owner, tokens, _blocked, _tested⟩ :=
      client_witness_spec crypto budget value snapshots history witness found
  exact let ⟨selectedSession, parsed, key, keyFound, created⟩ :=
      client_link_session crypto.crypto value.2.ledger.transcript snapshot linked linkFound
    ⟨snapshot, linked.session, key, head, tokens, selectedSession, by simpa only [accept] using parsed,
      keyFound, by simpa only [creation] using created⟩

/-- A true actual private-client decision supplies its original FS witness and session internally, including freshness and the literal unset stop flag. -/
theorem client_decision_witness {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK Value : Type}
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (budget : PqxdhDeploymentInterface.Budget)
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget) (winning : Bool)
    (value : Value × RegistrationNativeLedger.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (event : RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision crypto budget filter guess target winning value before = true) :
    before.flag = false ∧ ∃ witness,
      RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget value before.snapshots before.history = some witness ∧
      witness.target.session = target ∧ RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh witness before.history := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsKemExecution.clientDecision, Bool.and_eq_true,
    Bool.not_eq_true', RegistrationNativePlatformPublicAdapterLiveFsSkeleton.sessionRecord, decide_eq_true_iff] at event
  obtain ⟨⟨selected, sameSession, selectedEvent⟩, quiet⟩ := event
  have eligible : RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt
      (RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness crypto budget)
      filter selected value before.snapshots before.history = true :=
    match winning with
    | false => selectedEvent
    | true => RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt
        _ filter guess selected value before.snapshots before.history selectedEvent
  exact let ⟨_, _, witness, found, same, fresh⟩ :=
      (RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff _ filter selected value before.snapshots before.history).mp eligible
    ⟨quiet, witness, found, (congrArg (fun selected : RegistrationNativePlatformPublicAdapterLiveFsEvents.Target budget => selected.session) same).trans sameSession, fresh⟩

#guard_full_output_values link includes [
  RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal,
  RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink includes [link,
  RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession,
  RegistrationNativeBeaconFrontend.Owner.kemPublic, RegistrationNativeBeaconFrontend.Owner.kemHandle]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientWitness includes [
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientKernel,
  RegistrationNativePlatformPublicAdapterLiveFsClientWitnessCore.clientLink,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf]
#guard_full_output_values client_link_session includes [fs_link_session]
#guard_full_output_values client_witness_session includes [client_witness_spec, client_link_session, fs_link_session]
#guard_full_output_values client_decision_witness includes [
  RegistrationNativePlatformPublicAdapterLiveFsEvents.winningAt_eligibleAt,
  RegistrationNativePlatformPublicAdapterLiveFsEvents.eligibleAt_iff]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.fs_link_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.fs_link_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_link_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_link_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_session' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_witness_session

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_decision_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_decision_witness
