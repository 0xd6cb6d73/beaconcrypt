-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlAdBinding
/-! Exact raw Init buffers are retained forward by actual authentication and the original outgoing signing/hash/publication controller. Decoding uses the original successful encoding receipt, with all four signed buffers retained together. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Every actual accepted authentication retains exactly the same received four raw signed Init buffers. -/
theorem authentication_packet_init_fields (cells : QueryImpl CellSpec ProbComp)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (before after : StateH n source P KemSK)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support (simulateQ cells
      ((authenticateH crypto verify pin packet).run before))) :
    authenticated.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  simp only [authenticateH, finishNativeH, StateT.run, simulateQ_map] at supported
  obtain ⟨actual, member, returned⟩ := OracleComp.mem_support_map_peel _ _ supported
  have reply : actual.1 = .ok (events, .Accepted authenticated) := (congrArg Prod.fst returned).symm
  change actual ∈ support (simulateQ cells
    ((simulateQ (authenticationCallbacksH crypto verify) (RegistrationAuthenticationExecutor.begin pin packet)).run before)) at member
  rw [QueryImpl.simulateQ_mapStateTBase_run] at member
  have same : actual = (.ok (events, .Accepted authenticated), actual.2) := Prod.ext reply rfl
  have exactMember := same ▸ member
  exact (RegistrationAuthenticationExecutor.simulated_begin_accepted_request_provenance
    (cells.mapStateTBase (authenticationCallbacksH crypto verify)) pin packet events authenticated before actual.2 exactMember).2.1

section Publication
open RegistrationBeaconInitExecutor
variable {Encoded : Type}

private theorem init_continue_support {Input : Type} (action : RustM Input)
    (next : Input → OracleComp Spec (RustM (Result Encoded)))
    (published : registration.PublishedBeaconInit Encoded)
    (supported : .ok (.Ok published) ∈ support (continueWith action next)) :
    ∃ value, action = .ok value ∧ .ok (.Ok published) ∈ support (next value) := by
  cases action <;> simp_all [continueWith]

private theorem owned_init_fields_ext {left right : authentication.OwnedInitFields}
    (identity : left.identity_key = right.identity_key) (pre : left.pre_key = right.pre_key)
    (one : left.one_time_key = right.one_time_key) (pq : left.pq_key = right.pq_key) : left = right := by
  cases left
  cases right
  cases identity
  cases pre
  cases one
  cases pq
  rfl

private def InitPublicationFields (encode : registration.InitView → core.option.Option Encoded)
    (published : registration.PublishedBeaconInit Encoded) : Prop :=
  ∃ view, encode view = .Some published.encoded ∧
    published.pending.binding.init_fields = RegistrationAuthentication.ownedFields (RegistrationNativeWire.initPacket view)

private theorem init_ready_fields (encode : registration.InitView → core.option.Option Encoded)
    (pending : registration.BeaconInitReady) (published : registration.PublishedBeaconInit Encoded)
    (supported : .ok (.Ok published) ∈ support (ready encode pending)) : InitPublicationFields encode published := by
  obtain ⟨view, requested, returned⟩ := init_continue_support pending.message _ published supported
  have fields : view.fields = RegistrationSigningContinuations.retainedFields pending.state := by
    simp only [registration.BeaconInitReady.message, RegistrationSigningContinuations.retained_fields_exact,
      bind_tc_ok, RustM.ok.injEq] at requested
    cases requested
    rfl
  simp only [support_pure, Set.mem_singleton_iff] at returned
  cases encoded : encode view with
  | none =>
    rw [encoded, RegistrationSigningContinuations.failed_publication_preserves_fresh] at returned
    cases returned
  | some bytes =>
    obtain ⟨actual, ran, _control, _pin, _hash, identity, pre, one, pq, output⟩ :=
      RegistrationSigningContinuations.publication_retains_exact_request pending bytes
    have same : actual = published := by
      have current := returned
      rw [encoded] at current
      simpa using ran.symm.trans current.symm
    subst actual
    refine ⟨view, output ▸ encoded, ?_⟩
    apply owned_init_fields_ext
    · simpa only [RegistrationAuthentication.ownedFields, RegistrationNativeWire.initPacket, fields,
        RegistrationSigningContinuations.retainedFields] using identity
    · simpa only [RegistrationAuthentication.ownedFields, RegistrationNativeWire.initPacket, fields,
        RegistrationSigningContinuations.retainedFields] using pre
    · simpa only [RegistrationAuthentication.ownedFields, RegistrationNativeWire.initPacket, fields,
        RegistrationSigningContinuations.retainedFields] using one
    · simpa only [RegistrationAuthentication.ownedFields, RegistrationNativeWire.initPacket, fields,
        RegistrationSigningContinuations.retainedFields] using pq

private theorem init_hash_fields (encode : registration.InitView → core.option.Option Encoded)
    (pending : registration.BeaconInitHash) (published : registration.PublishedBeaconInit Encoded)
    (supported : .ok (.Ok published) ∈ support (fromHash encode pending)) : InitPublicationFields encode published := by
  obtain ⟨request, _, called⟩ := init_continue_support pending.request _ published supported
  simp only [mem_support_bind_iff] at called
  obtain ⟨digest, _, continued⟩ := called
  obtain ⟨effect, resumed, continued⟩ := init_continue_support
    (pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest))) _ published continued
  obtain ⟨next, actual, _retained⟩ := RegistrationSigningContinuations.beacon_init_hash_some_exact
    pending (RegistrationAuthenticationShared.digestArray digest)
  rw [actual] at resumed
  cases resumed
  exact init_ready_fields encode next published continued

private theorem init_ed_fields (encode : registration.InitView → core.option.Option Encoded)
    (pending : registration.BeaconEd25519Signing) (published : registration.PublishedBeaconInit Encoded)
    (supported : .ok (.Ok published) ∈ support (fromEd encode pending)) : InitPublicationFields encode published := by
  rw [fromEd.eq_def] at supported
  obtain ⟨request, _, called⟩ := init_continue_support pending.request _ published supported
  simp only [mem_support_bind_iff] at called
  obtain ⟨reply, _, continued⟩ := called
  cases actual : pending.resume reply with
  | fail error => rw [actual] at continued; simp at continued
  | div => rw [actual] at continued; simp at continued
  | ok effect => cases effect with
    | Ed25519SigningRequested next =>
      rw [actual] at continued
      exact init_ed_fields encode next published continued
    | HashRequested next =>
      rw [actual] at continued
      exact init_hash_fields encode next published continued
    | _ => rw [actual] at continued; simp at continued
termination_by edRank pending
decreasing_by exact ed_rank pending reply next actual

/-- Successful original Init publication retains all four raw signed buffers in the SAME encoded view and stored pending binding. -/
theorem free_init_publication_fields (encode : registration.InitView → core.option.Option Encoded)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) (published : registration.PublishedBeaconInit Encoded)
    (supported : .ok (.Ok published) ∈ support (begin encode control inputs coins pin)) :
    ∃ view, encode view = .Some published.encoded ∧
      published.pending.binding.init_fields = RegistrationAuthentication.ownedFields (RegistrationNativeWire.initPacket view) := by
  unfold begin at supported
  obtain ⟨effect, _actual, continued⟩ := init_continue_support (registration.begin_beacon_init control inputs coins pin)
    _ published supported
  cases effect with
  | Ed25519SigningRequested pending => exact init_ed_fields encode pending published continued
  | _ => simp at continued

/-- Forward readback of that same successful Init encoding fixes the pending binding's complete raw fields to the SAME decoded packet. -/
theorem free_init_decoded_fields
    (wire : RegistrationNativeWire.Wire) (readback : RegistrationNativeWire.InitReadBack wire)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) (published : registration.PublishedBeaconInit Pqxdh.Bytes)
    (packet : registration.InitPacket)
    (supported : .ok (.Ok published) ∈ support (begin wire.encodeInit control inputs coins pin))
    (decoded : RegistrationNativeWire.readInit wire published.encoded = some packet) :
    published.pending.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  obtain ⟨view, encoded, fields⟩ := free_init_publication_fields wire.encodeInit control inputs coins pin published supported
  have same := Option.some.inj ((readback view published.encoded encoded).symm.trans decoded)
  exact fields.trans (congrArg RegistrationAuthentication.ownedFields same)

end Publication

section Bundle
open RegistrationNativeBeaconFrontend
variable {I Auxiliary : Type} {base : OracleSpec I}

/-- The SAME successful free Bundle stores exactly the four raw signed buffers read from its own actual encoded packet. -/
theorem free_bundle_pending_init_fields (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (readback : RegistrationNativeWire.InitReadBack wire) (index : Nat)
    (owners afterOwners : State source)
    (environment afterEnvironment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State)
    (bytes : Pqxdh.Bytes) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit wire bytes = some packet)
    (supported : ((.ok (some bytes), afterOwners), afterEnvironment) ∈ support
      (((bundle (n := n) setup source wire index).run owners).run environment)) :
    ∃ (current : Owner source) (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes),
      afterOwners[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      pending.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  obtain ⟨owner, signed, oneTime, published, duringOwners, outgoingOwners, duringEnvironment, outgoingEnvironment,
      _found, _sameOwners, called, encoded, signedFound, _metadata, stored⟩ :=
    bundle_free_phase setup wire index owners environment bytes afterOwners afterEnvironment supported
  have original := RegistrationNativeBeaconPublication.nested_support source
    (outgoing (n := n) setup source index owner)
    (RegistrationBeaconInitExecutor.begin wire.encodeInit ⟨owner.pin.binding⟩ (inputs setup owner)
      ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin)
    duringOwners outgoingOwners duringEnvironment outgoingEnvironment (.ok (.Ok published)) called
  have fields := free_init_decoded_fields wire readback ⟨owner.pin.binding⟩ (inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin published packet original
    (by rw [encoded]; exact decoded)
  refine ⟨{signed with phase := .initSent published.pending oneTime}, published.pending, oneTime, ?_, rfl, fields⟩
  rw [stored]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp signedFound).1

end Bundle

section Handle
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
open RegistrationNativePlatformPublicAdapterLiveFsCellService
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing

/-- Every actual H Bundle success retains the four raw signed fields from its SAME decoded packet in the actual stored InitSent owner, under any fixed World and stop. -/
theorem control_bundle_pending_init_fields
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (index : Nat) (before after : StateH n control Unit Unit) (bytes : alloc.vec.Vec U8)
    (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice bytes) = some packet)
    (supported : (.ok (some bytes), after) ∈ support (simulateQ
      (CellService.impl (controlRuntime initial prepared).setup.source world stop + CellService.coins)
      ((bundleH (controlRuntime initial prepared).setup (controlRuntime initial prepared).checks
        (controlRuntime initial prepared).representation (controlRuntime initial prepared).created
        (controlRuntime initial prepared).selected (controlRuntime initial prepared).pairs
        (controlRuntime initial prepared).publicKey (controlRuntime initial prepared).challenge
        (controlRuntime initial prepared).writer index).run before))) :
    ∃ (current : RegistrationNativeBeaconFrontend.Owner control) (pending : registration.BeaconPending)
      (oneTime : PqxdhJointGapDh.ScalarBytes),
      after.1.1.beacons[index]? = some current ∧ current.phase = .initSent pending oneTime ∧
      pending.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  let cfg := controlRuntime initial prepared
  obtain ⟨ownersAfter, environmentAfter, reached, rejoined, original⟩ := bundle_free_supported
    controlTag controlHmac cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    world stop index before (.ok (some bytes), after) supported
  have original' : ((.ok (some (TranscriptAuthParts.absSlice bytes)), ownersAfter), environmentAfter) ∈ support
      (((RegistrationNativeBeaconFrontend.bundle (n := n)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
        control RegistrationNativeConcreteCodec.wire index).run (maskNativeH before.1.1).beacons).run
          (envPartH (maskNativeH before.1.1).server.world)) := by
    simpa only [RegistrationNativePlatformBundleEncodingMap.optional, Option.map_some] using original
  obtain ⟨current, pending, oneTime, found, phase, fields⟩ := free_bundle_pending_init_fields
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup controlHmac)
    RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.init_readback index
    (maskNativeH before.1.1).beacons ownersAfter (envPartH (maskNativeH before.1.1).server.world)
    environmentAfter (TranscriptAuthParts.absSlice bytes) packet decoded original'
  refine ⟨current, pending, oneTime, ?_, phase, fields⟩
  change after = _ at rejoined
  rw [rejoined]
  exact found

/-- The SAME raw Bundle, actual Accept and one-use Build retain those exact packet buffers in the already selected current InitSent owner. -/
theorem control_known_prefix_init_fields
    (initial : RegistrationNativeExperiment.Initial n Unit control)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared Unit)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction)
    (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (root : PqxdhSecretInputKdf.RootOutput) (index parsed ownerIndex : Nat)
    (before published accepted built : StateH n control Unit Unit) (bytes : Pqxdh.Bytes)
    (packet : registration.InitPacket) (exposed : Bool)
    (acceptReply : RustM (Option Nat) × List (Option CellService.Handle))
    (token : Nat) (application : Option (Slice U8)) (buildReply : RustM (Option (U64 × alloc.vec.Vec U8)))
    (current : RegistrationNativeBeaconFrontend.Owner control) (pending : registration.BeaconPending)
    (oneTime : PqxdhJointGapDh.ScalarBytes)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet)
    (found : built.1.1.beacons[ownerIndex]? = some current) (phase : current.phase = .initSent pending oneTime) :
    let cfg := controlRuntime initial prepared
    let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
    ((some bytes, []), published) ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.bundle ownerIndex)))).run before)) →
    (acceptReply, accepted) ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run published)) →
    (buildReply, built) ∈ support (simulateQ cells
      ((buildH cfg.setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
        cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.reservePeer cfg.helper cfg.writer
        token application).run accepted)) →
    pending.binding.init_fields = RegistrationAuthentication.ownedFields packet := by
  dsimp only
  intro bundled acceptSupported buildSupported
  let cfg := controlRuntime initial prepared
  let cells := CellService.impl cfg.setup.source (controlWorld direction) stop + CellService.coins
  obtain ⟨raw, sameBytes, rawSupported⟩ := raw_bundle_success_preimage cfg cells index parsed ownerIndex before published bytes bundled
  obtain ⟨actual, actualPending, actualOneTime, actualFound, actualPhase, fields⟩ :=
    control_bundle_pending_init_fields initial prepared (controlWorld direction) stop ownerIndex before published raw packet
      (by rw [sameBytes]; exact decoded) rawSupported
  have acceptedFrame := accept_interpreted_beacons cfg exposed index packet cells published (acceptReply, accepted) acceptSupported
  have builtFrame := build_beacons cfg (controlWorld direction) stop root token application accepted (buildReply, built) buildSupported
  have reached : built.1.1.beacons[ownerIndex]? = some actual := by
    change (beaconsH built)[ownerIndex]? = some actual
    rw [builtFrame, acceptedFrame]
    exact actualFound
  have same : actual = current := Option.some.inj (reached.symm.trans found)
  subst actual
  have phases : RegistrationNativeBeaconFrontend.Phase.initSent actualPending actualOneTime = .initSent pending oneTime :=
    actualPhase.symm.trans phase
  cases phases
  exact fields

end Handle
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_packet_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_packet_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_init_publication_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_init_publication_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_init_decoded_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_init_decoded_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_pending_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.free_bundle_pending_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_pending_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_bundle_pending_init_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_known_prefix_init_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_known_prefix_init_fields
