-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The concrete private witness of the live forward-secrecy record event. It is computed from the final state of the root/test-instrumented ordinary record model (`LiveDisclosureRootRecordModel`), whose trace keeps, for every lower send reached inside a ledger test, the full source state just before that send (`LiveDisclosureRootTestTrace.Snapshot`). The first snapshot is the lower send of the first admitted test. From it the witness reads the tested handle, the tested owner's current source kernel and its recorded lineage birth (`LiveDisclosureRootTestTarget.selected`), and the native KEM pool and Beacon roster at that moment.

The session coordinate is the KEM linkage of the tested handle. A Server peer handle is linked to the registration session captured at the source Build callback that installed the tested root (`LiveDisclosureRootRecordAuthenticationTarget.entry`); a Beacon owner handle is linked to the smallest session whose Build response in the public transcript carries the ciphertext of the owner's Finish input. The first coordinate is that session's parsed accept ordinal and the second is the smallest KEM creation index whose public key is the session's encapsulation key (`KemTargetRouting.encapsulationKey`, the verified PQ key of the session's accept bytes). For a Beacon owner handle the owner's own KEM creation must be that index, so the Beacon decapsulated with exactly that creation. The witness owner is the Beacon owner holding that creation, the linked token is the session handle, the depth is the kernel's current send counter, and the blocked values are the source lineage of the tested input (`RawCtxLiveLineage.forbidden`, which contains the target message key, the tested chain, its ancestors and the root) together with both halves of the initial cell. The witness also requires the snapshot handle to be the handle of the ledger's first admitted test (`TestState.first`), so the tested record always belongs to the challenge session. Out-of-range coordinates give no witness. The linkage is the S-KEMROUTE relation `builtFor` by construction (`linkage_selection`), and on every supported initialized record run the protected chain is the actual sending chain of the tested kernel (`tested_chain`). This module defines the witness and proves its bookkeeping laws; it contains no probability statement and no security claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget Handle)
open PqxdhKemIndCca (MlKem768PublicKey)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Witness Direction depthBound)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)
open RawCtxSourceChainHandles (Chain chainOf)
open ratchet (RatchetChain)

open Classical in
/-- The registration session linked to a tested Beacon owner, read from the public ledger transcript: the smallest session whose successful Build response carries the ciphertext of the owner's first successful Finish input. -/
noncomputable def ownerSession (wire : RegistrationNativeWire.Wire) (transcript : List PqxdhDeploymentInterface.Entry)
    (index : Nat) : Option Nat := do
  let raw ← PqxdhDeploymentTranscript.finishOf transcript index
  let ciphertext ← ((RegistrationNativeWire.ledgerCodec wire).read2 raw).bind (RegistrationNativeWire.ledgerCodec wire).ciphertext
  (List.range (PqxdhDeploymentTranscript.acceptCount transcript)).find? fun session =>
    decide (((PqxdhDeploymentTranscript.buildOf transcript session).bind fun response =>
      ((RegistrationNativeWire.ledgerCodec wire).read2 response.serialized).bind
        (RegistrationNativeWire.ledgerCodec wire).ciphertext) = some ciphertext)

/-- The KEM linkage of a tested handle: parsed accept ordinal, KEM creation index, linked session handle and Beacon owner. -/
structure Link where
  accept : Nat
  creation : Nat
  session : Nat
  owner : Nat

open Classical in
/-- KEM linkage of a tested handle and its registration session, from the public transcript, the list of created KEM public keys and the KEM handles of the Beacon roster (list index = owner index). The creation is the smallest index whose key is the session's encapsulation key. A Server peer's owner is the smallest Beacon owner holding that creation; a Beacon owner must itself hold that creation. -/
noncomputable def link (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (keys : List MlKem768PublicKey) (handles : List Nat)
    (handle : Handle) (session : Nat) : Option Link := do
  let accept ← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session
  let key ← RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto
    (RegistrationNativeWire.ledgerCodec wire) transcript session
  let creation ← keys.findIdx? fun candidate => decide (candidate = key)
  let owner ← match handle with
    | .peer _ => handles.findIdx? fun held => decide (held = creation)
    | .owner index => if handles[index]? = some creation then some index else none
  pure ⟨accept, creation, session, owner⟩

private theorem link_some (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (keys : List MlKem768PublicKey) (handles : List Nat)
    (handle : Handle) (session : Nat) (linked : Link) (found : link crypto wire transcript keys handles handle session = some linked) :
    ∃ key, linked.session = session ∧
      RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript linked.session = some linked.accept ∧
      RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto (RegistrationNativeWire.ledgerCodec wire)
        transcript linked.session = some key ∧
      keys[linked.creation]? = some key ∧ (∀ j < linked.creation, keys[j]? ≠ some key) ∧
      handles[linked.owner]? = some linked.creation ∧ (∀ index, handle = .owner index → linked.owner = index) := by
  have creationSpec : ∀ (creation : Nat) (key : MlKem768PublicKey),
      (keys.findIdx? fun candidate => decide (candidate = key)) = some creation →
        keys[creation]? = some key ∧ ∀ j < creation, keys[j]? ≠ some key := by
    intro creation key creationFound
    obtain ⟨bound, hit, before⟩ := List.findIdx?_eq_some_iff_getElem.mp creationFound
    refine ⟨by simpa [List.getElem?_eq_getElem bound] using hit, ?_⟩
    intro j small same
    have lt : j < keys.length := Nat.lt_trans small bound
    exact before j small (by simpa [List.getElem?_eq_getElem lt] using same)
  cases handle with
  | peer keyId =>
    simp only [link, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
    obtain ⟨accept, acceptFound, key, keyFound, creation, creationFound, owner, ownerFound, rfl⟩ := found
    obtain ⟨ownerBound, ownerHit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ownerFound
    exact ⟨key, rfl, acceptFound, keyFound, (creationSpec creation key creationFound).1,
      (creationSpec creation key creationFound).2, by simpa [List.getElem?_eq_getElem ownerBound] using ownerHit,
      fun index same => by cases same⟩
  | owner index =>
    simp only [link, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
    obtain ⟨accept, acceptFound, key, keyFound, creation, creationFound, rest⟩ := found
    by_cases held : handles[index]? = some creation
    · simp only [held, ↓reduceIte, Option.bind_some, Option.some.injEq] at rest
      subst rest
      exact ⟨key, rfl, acceptFound, keyFound, (creationSpec creation key creationFound).1,
        (creationSpec creation key creationFound).2, held, fun other same => by cases same; rfl⟩
    · simp [held] at rest

/-- The linkage satisfies the S-KEMROUTE relation `builtFor`: the linked session has the linkage's parsed accept ordinal and its encapsulation key is the public key of the linkage's KEM creation. -/
theorem link_builtFor (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (keys : List MlKem768PublicKey) (handles : List Nat)
    (handle : Handle) (session : Nat) (linked : Link) (found : link crypto wire transcript keys handles handle session = some linked) :
    RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor crypto wire transcript keys linked.accept linked.creation := by
  obtain ⟨key, _, accept, encapsulated, created, _⟩ := link_some crypto wire transcript keys handles handle session linked found
  exact ⟨linked.session, key, accept, encapsulated, created⟩

/-- The linkage keeps its session, its creation is the smallest KEM creation with the session's encapsulation key, its owner holds that creation, and a Beacon owner handle is its own owner. -/
theorem link_owner (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (transcript : List PqxdhDeploymentInterface.Entry) (keys : List MlKem768PublicKey) (handles : List Nat)
    (handle : Handle) (session : Nat) (linked : Link) (found : link crypto wire transcript keys handles handle session = some linked) :
    linked.session = session ∧ (∀ j < linked.creation, keys[j]? ≠ keys[linked.creation]?) ∧
      handles[linked.owner]? = some linked.creation ∧ (∀ index, handle = .owner index → linked.owner = index) := by
  obtain ⟨key, same, _, _, created, smallest, owned, own⟩ := link_some crypto wire transcript keys handles handle session linked found
  exact ⟨same, fun j small => by rw [created]; exact smallest j small, owned, own⟩

/-- The sending role of a tested handle. -/
def direction : Handle → Direction
  | .peer _ => .serverToBeacon
  | .owner _ => .beaconToServer

/-- The blocked 32-byte values of a tested send at lineage position `position` of `birth`: the source lineage of the tested input (target message key, tested chain, its ancestors and the root) and both halves of the initial cell. -/
noncomputable def blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat) :
    List RatchetChain :=
  RawCtxLiveLineage.forbidden crypto id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput birth position) ++
    [chainOf crypto id (.initialFirst (.root birth.root)), chainOf crypto id (.initialSecond (.root birth.root))]

/-- The blocked list contains the whole forbidden lineage of the tested input. -/
theorem forbidden_subset (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat) :
    RawCtxLiveLineage.forbidden crypto id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput birth position) ⊆
      blocked crypto birth position :=
  List.subset_append_left _ _

/-- The blocked list contains the session root and both initial-cell halves. -/
theorem initial_blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat) :
    birth.root ∈ blocked crypto birth position ∧
      chainOf crypto id (.initialFirst (.root birth.root)) ∈ blocked crypto birth position ∧
      chainOf crypto id (.initialSecond (.root birth.root)) ∈ blocked crypto birth position := by
  refine ⟨?_, by simp [blocked], by simp [blocked]⟩
  apply forbidden_subset
  have origin := RawCtxSourceLineagePositions.earlier_mem
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendOrigin birth) 0 position (Nat.zero_le _)
  have rooted : (Chain.root birth.root : Chain RatchetChain) ∈
      RawCtxLiveLineage.lineage (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendOrigin birth) := by
    cases birth <;> simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendOrigin, RawCtxLiveLineage.lineage]
  have root : (Chain.root birth.root : Chain RatchetChain) ∈
      RawCtxLiveLineage.lineage (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput birth position) :=
    RawCtxLiveLineage.ancestor_subset _ _ origin rooted
  exact RawCtxLiveLineage.ancestor_forbidden crypto id _ _ root

section Record
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Trace (n := n) configuration created credential
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- The live-read history kept in a record trace. -/
noncomputable def history (trace : Trace) : History source KemSK := trace.1.2.1.history

/-- The native experiment state recorded just before a tested lower send. -/
noncomputable def native (snapshot : Snapshot (n := n) configuration created credential) : RegistrationNativeExperiment.State n KemSK source :=
  snapshot.before.1.1.1.1.1

/-- The registration session of a tested snapshot. A Server peer's session is the private source Build occurrence that installed the tested root (`LiveDisclosureRootRecordAuthenticationTarget.entry`, the session handle captured at the Build callback recorded with the root origin). A Beacon owner's session is read from the public transcript (`ownerSession`). -/
noncomputable def testedSession (transcript : List PqxdhDeploymentInterface.Entry) (snapshot : Snapshot (n := n) configuration created credential) :
    Option Nat :=
  match snapshot.scope.handle with
  | .peer _ => (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry configuration created credential
      snapshot).map RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.Captured.session
  | .owner index => ownerSession canonical transcript index

/-- The KEM linkage of a tested snapshot: its session, the public transcript, the created KEM public keys and the Beacon KEM handles at the tested send. -/
noncomputable def snapshotLink (transcript : List PqxdhDeploymentInterface.Entry) (snapshot : Snapshot (n := n) configuration created credential) :
    Option Link := do
  let session ← testedSession configuration created credential transcript snapshot
  link setup.source.crypto canonical transcript ((native configuration created credential snapshot).pool.keys.map Prod.fst)
    ((native configuration created credential snapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle) snapshot.scope.handle session

/-- The concrete live forward-secrecy witness of a final record-model outcome: the first tested lower send, its live source kernel and lineage birth, and its KEM linkage. It is `none` when no test reached a lower send, the tested owner has no live kernel or recorded birth, the handle is not KEM-linked, or a coordinate is outside the budget. The read history is not used. -/
noncomputable def witness (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State) (trace : Trace)
    (_history : History source KemSK) : Option (Witness budget) := do
  let snapshot ← trace.2.head?
  let found ← RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot
  let linked ← snapshotLink configuration created credential value.2.ledger.transcript snapshot
  if value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle then
    if depthFits : found.2.refined.control.send_sequence.val < depthBound budget then
      if acceptFits : linked.accept < budget.accept then
        if creationFits : linked.creation < budget.capacity then
          some { target := { session := (⟨linked.accept, acceptFits⟩, ⟨linked.creation, creationFits⟩),
                             direction := direction snapshot.scope.handle,
                             depth := ⟨found.2.refined.control.send_sequence.val, depthFits⟩ },
                 owner := linked.owner, tokens := [linked.session],
                 blocked := blocked setup.source found.1.birth found.2.refined.control.send_sequence.val }
        else none
      else none
    else none
  else none

noncomputable example (budget : Budget) (Value : Type) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.WitnessFn budget source KemSK Value Trace :=
  witness configuration created credential budget

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every witness is read off the first tested snapshot, its selected source kernel and birth, and its KEM linkage. -/
theorem witness_spec (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State) (trace : Trace)
    (h : History source KemSK) (w : Witness budget) (found : witness configuration created credential budget value trace h = some w) :
    ∃ snapshot origin current linked, trace.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
        some (origin, current) ∧
      snapshotLink configuration created credential value.2.ledger.transcript snapshot = some linked ∧
      w.target.session.1.val = linked.accept ∧ w.target.session.2.val = linked.creation ∧
      w.target.direction = direction snapshot.scope.handle ∧
      w.target.depth.val = current.refined.control.send_sequence.val ∧
      w.owner = linked.owner ∧ w.tokens = [linked.session] ∧
      w.blocked = blocked setup.source origin.birth current.refined.control.send_sequence.val ∧
      value.2.ledger.test.map PqxdhDeploymentSecrecy.TestState.first = some snapshot.scope.handle := by
  simp only [witness, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨snapshot, head, ⟨origin, current⟩, selected, linked, linkFound, rest⟩ := found
  split_ifs at rest with tested depthFits acceptFits creationFits
  cases rest
  exact ⟨snapshot, origin, current, linked, head, selected, linkFound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, tested⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The tested snapshot belongs to the ledger's admitted test session: its handle is the handle of the first admitted test (`TestState.first`), whose hidden bit is the challenge bit. -/
theorem tested_handle (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State) (trace : Trace)
    (h : History source KemSK) (w : Witness budget) (found : witness configuration created credential budget value trace h = some w) :
    ∃ snapshot test, trace.2.head? = some snapshot ∧ value.2.ledger.test = some test ∧ test.first = snapshot.scope.handle ∧
      w.target.direction = direction test.first := by
  obtain ⟨snapshot, _, _, _, head, _, _, _, _, directed, _, _, _, _, tested⟩ :=
    witness_spec configuration created credential budget value trace h w found
  obtain ⟨test, present, first⟩ := Option.map_eq_some_iff.mp tested
  exact ⟨snapshot, test, head, present, first, by rw [first]; exact directed⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The witness is a function of the outcome. -/
theorem witness_unique (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State) (trace : Trace)
    (h : History source KemSK) (w w' : Witness budget)
    (first : witness configuration created credential budget value trace h = some w)
    (second : witness configuration created credential budget value trace h = some w') : w = w' :=
  Option.some.inj (first.symm.trans second)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- KEM linkage of the witness (S-KEMROUTE `builtFor`). The witness session satisfies `builtFor` on the final public transcript and the KEM creation list at the tested send; its creation is the smallest one with the session's encapsulation key; the witness owner is a Beacon owner holding that creation, and a tested Beacon owner is the witness owner itself; the linked token is the handle's registration session. -/
theorem linkage_selection (budget : Budget) {Value : Type} (value : Value × RegistrationNativeLedger.State) (trace : Trace)
    (h : History source KemSK) (w : Witness budget) (found : witness configuration created credential budget value trace h = some w) :
    ∃ snapshot session, trace.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterKemTargetRouting.builtFor setup.source.crypto canonical value.2.ledger.transcript
        ((native configuration created credential snapshot).pool.keys.map Prod.fst) w.target.session.1.val w.target.session.2.val ∧
      (∀ j < w.target.session.2.val, ((native configuration created credential snapshot).pool.keys.map Prod.fst)[j]? ≠
        ((native configuration created credential snapshot).pool.keys.map Prod.fst)[w.target.session.2.val]?) ∧
      ((native configuration created credential snapshot).beacons.map RegistrationNativeBeaconFrontend.Owner.kemHandle)[w.owner]? =
        some w.target.session.2.val ∧
      (∀ index, snapshot.scope.handle = .owner index → w.owner = index) ∧
      w.target.direction = direction snapshot.scope.handle ∧
      testedSession configuration created credential value.2.ledger.transcript snapshot = some session ∧ w.tokens = [session] := by
  obtain ⟨snapshot, origin, current, linked, head, _, linkFound, accept, creation, directed, _, owner, tokens, _, _⟩ :=
    witness_spec configuration created credential budget value trace h w found
  simp only [snapshotLink, Option.bind_eq_bind, Option.bind_eq_some_iff] at linkFound
  obtain ⟨session, sessionFound, linkFound⟩ := linkFound
  obtain ⟨same, smallest, owned, own⟩ := link_owner _ _ _ _ _ _ session linked linkFound
  refine ⟨snapshot, linked.session, head, ?_, ?_, ?_, ?_, directed, by rw [same]; exact sessionFound, tokens⟩
  · rw [accept, creation]
    exact link_builtFor _ _ _ _ _ _ session linked linkFound
  · rw [creation]
    exact smallest
  · rw [owner, creation]
    exact owned
  · intro index same
    rw [owner]
    exact own index same

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- A selected tested kernel is the tested owner's current source kernel. -/
theorem selected_kernel (snapshot : Snapshot (n := n) configuration created credential)
    (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin) (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
      some (origin, current)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.kernel configuration created credential snapshot = some current := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at chosen
  obtain ⟨kernel, present, _, _, _, same⟩ := chosen
  rw [present, same]

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- On every supported run of the initialized record model, the witness is attached to an actually recorded tested lower send: the first snapshot is in the final trace and satisfies the trace's scope validity; its selected kernel is the live source kernel of the tested owner with the recorded birth and its role-specific root association; the witness depth is that kernel's send counter; the tested input is the birth-relative lineage handle at that counter; the kernel's actual sending chain is that input's chain; and the forbidden lineage of that input, including the actual sending chain, is blocked. -/
theorem tested_chain (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) mode) A)
    (result : A × RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.State (n := n) configuration
      ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (budget : Budget) (h : History source KemSK) (w : Witness budget)
    (found : witness configuration ready.initial.created ready.initial.credential budget (result.1, result.2.1) result.2.2 h = some w) :
    ∃ snapshot origin current, snapshot ∈ result.2.2.2 ∧ result.2.2.2.head? = some snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created ready.initial.credential
        snapshot = some (origin, current) ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestValidity.Valid configuration ready.initial.created ready.initial.credential
        snapshot ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.Associated configuration ready.initial.created ready.initial.credential
        snapshot origin ∧
      w.target.depth.val = current.refined.control.send_sequence.val ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.input configuration ready.initial.created ready.initial.credential
        snapshot = some (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth w.target.depth.val) ∧
      current.refined.send_chain =
        chainOf setup.source id (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth w.target.depth.val) ∧
      current.refined.send_chain ∈ w.blocked ∧
      RawCtxLiveLineage.forbidden setup.source id
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin.birth w.target.depth.val) ⊆ w.blocked := by
  obtain ⟨snapshot, origin, current, linked, head, chosen, _, _, _, _, depth, _, _, blockedEq, _⟩ :=
    witness_spec configuration ready.initial.created ready.initial.credential budget (result.1, result.2.1) result.2.2 h w found
  have recorded : snapshot ∈ result.2.2.2 := by
    obtain ⟨rest, split⟩ := List.head?_eq_some_iff.mp head
    rw [split]
    exact List.mem_cons_self
  have present := selected_kernel configuration ready.initial.created ready.initial.credential snapshot origin current chosen
  obtain ⟨valid, origin', chosen', associated, input, chain⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTarget.initialized configuration correct objects ensureInit serverEd
      identityIndex identifier rng previous packet ready returned bounds mode work result supported snapshot recorded current present
  have same : origin' = origin := by
    rw [chosen] at chosen'
    exact (Prod.mk.inj (Option.some.inj chosen')).1.symm
  subst same
  have covered : RawCtxLiveLineage.forbidden setup.source id
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.sendInput origin'.birth w.target.depth.val) ⊆ w.blocked := by
    rw [blockedEq, depth]
    exact forbidden_subset setup.source origin'.birth current.refined.control.send_sequence.val
  refine ⟨snapshot, origin', current, recorded, head, chosen, valid, associated, depth, by rw [depth]; exact input,
    by rw [depth]; exact chain, ?_, covered⟩
  rw [depth] at covered
  rw [chain]
  exact covered (RawCtxLiveLineage.ancestor_forbidden setup.source id _ _ (RawCtxLiveLineage.self_mem _))

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.ownerSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.Link' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.Link

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link_builtFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link_builtFor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.link_owner

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.direction' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.direction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.forbidden_subset

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.initial_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.initial_blocked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_spec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.tested_handle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.tested_handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.witness_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.linkage_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.linkage_selection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.selected_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.selected_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.tested_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness.tested_chain
