-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkBeaconFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformSdkCreateFrame
import BeaconcryptCore.Refinement.AdapterPublicBundleReached
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinish
import BeaconcryptCore.Computational.RegistrationNativeFinishTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuildCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView

/-! The honest registration prefix retains its actual moved token, exact Init buffers, shared AD hash and first-record execution, and the postkernel installed by the very same Build call. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeBeaconFrontend (Owner)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (core modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (payload prefixClient)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux (build_fields bundle_fields accept_receipt)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native := RegistrationNativeExperiment.State n Unit control
private abbrev PrefixResult := ((Option Response × Ledger) × Native (n := n)) × Unit

local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup
local notation "SourceLocal" => RegistrationServerRootCompiler.Local n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "view" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.keyView
local notation "erased" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.erased
local notation "reserveFrame" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
local notation "joint" => RegistrationNativePlatformSourceSealTrace.joint
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept



structure BuildReceipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created) (result : PrefixResult (n := n)) where
  encoded : Pqxdh.Bytes
  response : registration.SignedResponseView
  owner : RegistrationNativeBeaconFrontend.Owner control
  pending : registration.BeaconPending
  oneTime : PqxdhJointGapDh.ScalarBytes
  token : peer.ConsumedRegistration
  current : pqxdh.ServerState
  pin : session.ServerAuthenticationPin
  availability : pqxdh.KeyIdAvailability
  application : Slice U8
  initial : registration.ServerInitialKdf
  hashed : registration.ServerResponseHash
  beforeRecord : SourceLocal × Unit
  afterRecord : SourceLocal × Unit
  pendingAd : registration.ServerAdHash
  adDigest : CtxRomAuth.CtxDigest
  server : PqxdhRecordLiftWorld.Server
  peer : RawCtxServerRouting.Peer (Std.Array U8 151#usize)
  reply : result.1.1.1 = some ⟨encoded, 1#u64⟩
  decoded : RegistrationNativeWire.readResponse wire encoded = some (RegistrationNativeWire.responsePacket response)
  found : result.1.2.beacons[0]? = some owner
  phase : owner.phase = .initSent pending oneTime
  initFields : token.agreement.binding.init_fields = pending.binding.init_fields
  started : BeaconcryptCore.Refinement.RegistrationAd.ServerAdmission current pin availability token.agreement application initial
  fields : RegistrationNativePlatformPublicAdapterLiveDisclosureResponsePublicationView.Fields hashed response
  trace : RegistrationNativePlatformRecordTrace.Trace
    (fun query => joint (RegistrationNativePlatformServerCompletion.records coins (taggedSetup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) query))
    (fun request => joint (RegistrationNativePlatformSourceSeal.sealing coins (taggedSetup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) view () allocation request))
    (fun transcript => joint (RegistrationNativePlatformSourceSeal.hash coins (taggedSetup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) erased transcript))
    (fun request => joint (RegistrationNativePlatformSourceBuild.write (RegistrationNativePlatformConcreteSource.helper reserveFrame) request))
    initial hashed beforeRecord afterRecord
  adResumed : pendingAd.resume (.Some (RegistrationAuthenticationShared.digestArray adDigest)) = .ok (.Ok initial)
  adCached : RegistrationNativeWorldCache.cache result.1.2 ((), PqxdhRefinement.absBytes pendingAd.input) = some adDigest
  recordCache : afterRecord.1.world.1.primitive.2 ≤ RegistrationNativeWorldCache.cache result.1.2
  pendingFields : pendingAd.binding.init_fields = pending.binding.init_fields
  adStarted : registration.begin_server_completion current pin availability token.agreement application = .ok (.Ok pendingAd)
  payload : application = RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload
  matched : Nonempty (RegistrationNativeMatchedServerInput.Receipt (n := n) (taggedSetup sharedTag hmac)
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks wire
    RegistrationNativePlatformPublicAdapterRouting.route
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac)
    created owner oneTime token pin (RegistrationNativeWorldCache.cache result.1.2))
  ready : PqxdhRecordLiftWorld.BeaconReady result.1.2.server.world.world.1 owner.worldOwner
  installed : result.1.2.server.world.world.1.server = some server
  peerFound : server.records.server.peers 1#u64 = some peer
  kernel : peer.kernel = hashed.kernel

def BuildReceiptClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  ∀ created result, some (created, result) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) →
    Nonempty (BuildReceipt sharedTag hmac created result)


private theorem create_world_ready (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before after : Native (n := n)) (previous next : Unit) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner control)
    (found : after.beacons[index]? = some owner)
    (supported : ((.ok (some index), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.create edPin mlPin keyId))).run before).run previous)) :
    RegistrationNativeBundleTerminal.Ready after.server.world.world.1 owner.worldOwner := by
  let plain := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac
  let converted := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCreate.typed_create] at supported
  have native : (.ok (some index), after) ∈ support
      ((RegistrationNativeExperiment.beacon plain RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks converted
        created (RegistrationNativeBeaconFrontend.create plain control edPin mlPin keyId)).run before) :=
    RegistrationNativePlatformHashReceipt.native_support coins _ _ previous next supported
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at native
  obtain ⟨⟨⟨⟨reply, ownersAfter⟩, envAfter⟩, rawAfter⟩, called, returned⟩ := native
  have replyEq : reply = .ok (some index) := (congrArg Prod.fst returned).symm
  rw [replyEq] at called
  obtain ⟨prepared, leadingOwners, leadingEnv, middle, _prepared, appended⟩ := RegistrationNativeBeaconBirth.create_supported
    plain control (RegistrationNativeExperiment.trusted plain RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      converted created control) edPin mlPin keyId before.beacons
      (RegistrationWorldAgreementCompiler.erase before.server.world) before index ownersAfter envAfter rawAfter called
  obtain ⟨born, allocatedAt, worldOwner, final, _generated, allocated, exactResult⟩ := RegistrationNativeBeaconBirth.append_supported
    plain control (RegistrationNativeExperiment.trusted plain RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      converted created control) edPin keyId prepared.pin prepared.identity prepared.prekey leadingOwners leadingEnv middle
      (((.ok (some index), ownersAfter), envAfter), rawAfter) appended
  have exactOwner : owner.worldOwner = worldOwner := by
    have roster : after.beacons = ownersAfter := congrArg (fun result => result.2.beacons) returned
    have indexEq : index = leadingOwners.length := by
      simpa only [Prod.mk.injEq, RustM.ok.injEq, Option.some.injEq] using congrArg (fun result => result.1.1.1) exactResult
    have ownersEq : ownersAfter = leadingOwners ++ [RegistrationNativeBeaconBirth.owner plain control
        prepared.pin prepared.identity prepared.prekey born worldOwner] := congrArg (fun result => result.1.1.2) exactResult
    rw [roster, ownersEq, indexEq, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at found
    exact congrArg RegistrationNativeBeaconFrontend.Owner.worldOwner (Option.some.inj found.symm)
  obtain ⟨position, world⟩ := RegistrationNativePlatformSdkCreateFrame.appended plain
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks converted created keyId edPin .fresh
      allocatedAt (worldOwner, final) allocated
  dsimp only at position world
  have exactWorld : after.server.world.world.1.owners = final.server.world.world.1.owners :=
    (congrArg (fun result => result.2.server.world.world.1.owners) returned).trans
      (congrArg (fun result => result.2.server.world.world.1.owners) exactResult)
  apply Or.inl
  rw [exactWorld, exactOwner, world, position, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private theorem bundle_world_ready (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (index : Nat) (owner current : RegistrationNativeBeaconFrontend.Owner control)
    (before after : Native (n := n)) (previous next : Unit) (raw : Pqxdh.Bytes)
    (found : before.beacons[index]? = some owner) (phase : owner.phase = .fresh)
    (currentFound : after.beacons[index]? = some current)
    (ready : RegistrationNativeBundleTerminal.Ready before.server.world.world.1 owner.worldOwner)
    (supported : ((.ok (some raw), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle index))).run before).run previous)) :
    PqxdhRecordLiftWorld.BeaconReady after.server.world.world.1 current.worldOwner := by
  let plain := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.setup hmac
  let converted := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation hmac
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBundle.typed_bundle] at supported
  change ((.ok (some raw), after), next) ∈ support
    (((RegistrationNativePlatformExperiment.bundle coins plain RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks converted
      created control (RegistrationNativePlatformConcreteSource.writer
        RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets) index).run before).run previous) at supported
  have metadata := RegistrationNativePlatformBundleMetadata.native_bundle coins plain
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks converted created control
    (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
    index before after previous next (.ok (some raw)) supported
  have worldOwner : current.worldOwner = owner.worldOwner := by
    have selected := congrArg (fun owners => owners[index]?) metadata
    simp only [List.getElem?_map, currentFound, found, Option.map_some] at selected
    have fields : RegistrationNativeOwnerFields.metadata current = RegistrationNativeOwnerFields.metadata owner := Option.some.inj selected
    simpa only [RegistrationNativeOwnerFields.metadata] using congrArg RegistrationNativeBeaconFrontend.Owner.worldOwner fields
  rw [RegistrationNativeBundleLifetime.fresh coins plain RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    converted created (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
      index owner before previous found phase ready, support_map] at supported
  obtain ⟨middle, called, same⟩ := supported
  have snapshot := AdapterPublicBundleReached.fresh_snapshot coins plain
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks converted created
    (RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets)
    index owner before previous middle called
  have owners : middle.1.2.server.world.world.1.owners = before.server.world.world.1.owners := congrArg Prod.fst snapshot
  have below : owner.worldOwner < middle.1.2.server.world.world.1.owners.length := by
    rw [owners]
    rcases ready with fresh | supplied
    · exact (List.getElem?_eq_some_iff.mp fresh).1
    · exact (List.getElem?_eq_some_iff.mp supplied).1
  have value := congrArg (fun result => result.1.1) same
  have state : after = RegistrationNativeBundleLifecycle.after index owner middle.1.1.1 middle.1.1.2 middle.1.2 :=
    (congrArg (fun result => result.1.2) same).symm
  cases reply : middle.1.1.2 with
  | fail error | div =>
    simp only [reply, RegistrationNativeBundleLifecycle.value, RegistrationNativePlatformFrontend.publicBytes] at value
    cases value
  | ok optional => cases optional with
    | Err aborted =>
      simp only [reply, RegistrationNativeBundleLifecycle.value, RegistrationNativePlatformFrontend.publicBytes] at value
      cases value
    | Ok finished =>
      change after.server.world.world.1.owners[current.worldOwner]? = _
      rw [worldOwner, state]
      simp only [reply, RegistrationNativeBundleLifecycle.after, RegistrationNativeBundleTerminal.after,
        RegistrationNativeBundleTerminal.advancedWorld]
      exact List.getElem?_set_self below

private theorem accept_world_owners (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (before after : Native (n := n)) (previous next : Unit) (handle : Nat)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire raw = some packet)
    (supported : ((.ok (some handle), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run before).run previous)) :
    after.server.world.world.1.owners = before.server.world.world.1.owners := by
  have inside : raw.length ≤ CborSizing.maxMessageSize := by
    by_contra outside
    simp only [RegistrationNativeWire.readInit, ite_eq_right outside] at decoded
    cases decoded
  have read : RegistrationNativeConcreteCodec.wire.decodeInit raw = some packet := by
    simpa only [RegistrationNativeWire.readInit, ite_eq_left inside] using decoded
  let input := FrameCodecReadBack.inputSlice raw (inside.trans Transport.message_limit_representable)
  have inputBytes : TranscriptAuthParts.absSlice input = raw := by
    simp only [input, FrameCodecReadBack.inputSlice, TranscriptAuthParts.absSlice, List.map_map,
      Function.comp_def, ProtocolComposition.absByte_concreteByte]
    exact List.map_id raw
  let functional := RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.functional hmac
  have same : (RegistrationNativePlatformExtractedSdkServer.Accept.native (n := n) (mlSource := control)
      coins (taggedSetup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire)
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
      RegistrationNativePlatformPublicAdapterRouting.route RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac)
      created input) = implementation sharedTag hmac created credential (.inr (.accept packet)) := by
    rw [RegistrationNativePlatformExtractedSdkServer.Accept.native_current coins (taggedSetup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
      RegistrationNativePlatformPublicAdapterRouting.route RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created input functional]
    simp only [AdapterPublicServerAcceptDispatch.native, inputBytes, read]
    rfl
  have native := supported
  rw [← same] at native
  have retained := RegistrationNativePlatformSdkBeaconFrame.accept coins (taggedSetup sharedTag hmac)
    (RegistrationNativeWire.ledgerCodec wire) RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveRegistration
    RegistrationNativePlatformPublicAdapterRouting.route RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source.verify
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created functional
    input before previous ((.ok (some handle), after), next) native
  exact congrArg (fun value => value.2.2) retained

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem build_world_owners (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : Native (n := n)) (previous next : Unit)
    (supported : ((.ok (some (assigned, raw)), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    after.server.world.world.1.owners = before.server.world.world.1.owners := by
  let setup := taggedSetup sharedTag hmac
  let codec := RegistrationNativeWire.ledgerCodec wire
  let reservePeer := RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePeer
  let owned := RegistrationNativeMldsa.owned control credential
  let helper := RegistrationNativePlatformConcreteSource.helper RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reserveFrame
  let writer := RegistrationNativePlatformConcreteSource.writer RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime.reservePackets
  obtain ⟨vector, _bytes, called⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation
    sharedTag hmac created handle application assigned raw before after previous next supported
  obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt
    sharedTag hmac created handle application assigned raw before after previous next supported
  let cut := receipt.cut
  rw [← RegistrationNativePlatformExtractedSourceSeal.build_source coins setup codec view () allocation erased reservePeer owned helper writer handle application] at called
  simp only [RegistrationNativePlatformExtractedSourceSeal.build, RegistrationNativePlatformSourceBuild.buildSource,
    RegistrationNativePlatformCompletionSdk.build, StateT.run, cut.tokenTaken, cut.applicationSome] at called
  have vectorEq : vector = receipt.vector := by
    apply Subtype.ext
    exact List.map_injective_iff.mpr PqxdhRefinement.absByte_injective (_bytes.symm.trans receipt.bytes)
  subst vector
  have sourceCall : ((.ok (some (assigned, receipt.vector)), after.server), next) ∈ support
      (((RegistrationNativePlatformCompletionSdk.complete (RegistrationNativePlatformCompletionSdk.nativeAdHash coins)
        (RegistrationNativePlatformSourceBuild.pin coins) (id <$> StateT.lift reservePeer)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins)
        (RegistrationNativePlatformExtractedSdkServer.Build.sourceFinish coins setup codec view () allocation helper erased owned writer)
        cut.token cut.plaintext).run cut.current).run previous) := by
    simpa only [id_map, StateT.run, RegistrationNativePlatformExtractedSdkServer.Build.sourceFinish] using called
  have fullCall : ((.ok (some (assigned, receipt.vector)), {before with server := after.server}), next) ∈ support
      (((RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformCompletionSdk.complete (RegistrationNativePlatformCompletionSdk.nativeAdHash coins)
          (RegistrationNativePlatformSourceBuild.pin coins) (id <$> StateT.lift reservePeer)
          (RegistrationNativePlatformCompletionSdk.nativePresent coins)
          (RegistrationNativePlatformExtractedSdkServer.Build.sourceFinish coins setup codec view () allocation helper erased owned writer)
          cut.token cut.plaintext)).run {before with server := cut.current}).run previous) := by
    simp only [RegistrationNativePlatformExperiment.server, StateT.run, map_apply, support_map]
    exact ⟨((.ok (some (assigned, receipt.vector)), after.server), next), sourceCall, rfl⟩
  have kept := RegistrationNativePlatformSdkBeaconFrame.complete coins setup codec view () allocation helper erased owned writer
    reservePeer id cut.token cut.plaintext {before with server := cut.current} previous
    ((.ok (some (assigned, receipt.vector)), {before with server := after.server}), next) fullCall
  have afterOwners : after.server.world.world.1.owners = cut.current.world.world.1.owners := congrArg (fun image => image.2.2) kept
  have taken := cut.tokenTaken
  simp only [RegistrationServerSdkSource.take, receipt.row, Prod.mk.injEq] at taken
  exact afterOwners.trans (congrArg (fun state => state.world.world.1.owners) taken.2.symm)

private theorem typed_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (before : Native (n := n)) (empty : before.server.consumed = []) (emptyOwners : before.beacons = [])
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × Native (n := n)) × Unit)
    (encoded : Pqxdh.Bytes) (reply : result.1.1 = .ok (some (1#u64, encoded)))
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created credential)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program edPin mlPin keyId
        RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)).run before).run previous))
    (ledger : Ledger) :
    Nonempty (BuildReceipt sharedTag hmac created
      (((some ⟨encoded, 1#u64⟩, ledger), result.1.2), result.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨createdResult, createCall, following⟩ := supported
  obtain ⟨prior, createdReply, present, fresh, pinEq, _publicKey, createFrame⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.create sharedTag hmac created credential
      edPin mlPin keyId before previous createdResult createCall
  rw [createdReply] at following
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨bundled, bundleCall, following⟩ := following
  obtain ⟨⟨raw, bundleReply⟩, bundleFrame⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.bundle
    sharedTag hmac created credential before.beacons.length prior createdResult.1.2 present fresh createdResult.2 bundled bundleCall
  have actualBundle : ((.ok (some raw), bundled.1.2), bundled.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.bundle before.beacons.length))).run createdResult.1.2).run createdResult.2) := by
    have same : ((.ok (some raw), bundled.1.2), bundled.2) = bundled := by rw [← bundleReply]
    exact same.symm ▸ bundleCall
  obtain ⟨owner, pending, oneTime, packet, found, phase, read, expectedPin, tuple⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.bundle_fields sharedTag hmac created before.beacons.length prior createdResult.1.2 bundled.1.2 present
      createdResult.2 bundled.2 raw actualBundle
  have createSuccess : ((.ok (some before.beacons.length), createdResult.1.2), createdResult.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.create edPin mlPin keyId))).run before).run previous) := by
    have same : ((.ok (some before.beacons.length), createdResult.1.2), createdResult.2) = createdResult := by rw [← createdReply]
    exact same.symm ▸ createCall
  have worldFresh := create_world_ready sharedTag hmac created edPin mlPin keyId before createdResult.1.2 previous
    createdResult.2 before.beacons.length prior present createSuccess
  have worldReady := bundle_world_ready sharedTag hmac created before.beacons.length prior owner createdResult.1.2
    bundled.1.2 createdResult.2 bundled.2 raw present fresh found worldFresh actualBundle
  obtain ⟨sameOwner, samePending, sameOneTime, samePacket, sameFound, samePhase, sameRead, rawFields⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.bundle_init_fields
      sharedTag hmac created before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have ownerEq : sameOwner = owner := Option.some.inj (sameFound.symm.trans found)
  subst sameOwner
  have pendingEq : samePending = pending := (RegistrationNativeBeaconFrontend.Phase.initSent.inj (samePhase.symm.trans phase)).1
  have packetEq : samePacket = packet := Option.some.inj (sameRead.symm.trans read)
  subst samePacket
  rw [pendingEq] at rawFields
  obtain ⟨parsedPacket, identity, keys, decoded, identityRead, tupleRead, _length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCallbacks.published
      sharedTag hmac created credential before.beacons.length createdResult.1.2 bundled.1.2 createdResult.2 bundled.2 raw actualBundle
  have samePacket : parsedPacket = packet := Option.some.inj (decoded.symm.trans read)
  subst parsedPacket
  have consumed : bundled.1.2.server.consumed = [] :=
    (congrArg (fun fields => fields.2.2.1) bundleFrame).trans
      ((congrArg (fun fields => fields.2.2.1) createFrame).trans empty)
  rw [bundleReply] at following
  dsimp only at following
  rw [read] at following
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptBuild.program,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at following
  obtain ⟨accepted, acceptCall, built⟩ := following
  obtain ⟨_accepted, acceptedReply, _live, _pin, _binding⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAcceptFields.operation (n := n) sharedTag hmac created credential
      packet identity keys identityRead tupleRead bundled.1.2 consumed bundled.2 accepted acceptCall
  let handle := bundled.1.2.server.sessions.length
  rw [acceptedReply] at built
  simp only [simulateQ_spec_query] at built
  have buildCall : ((.ok (some (1#u64, encoded)), result.1.2), result.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)))).run accepted.1.2).run accepted.2) := by
    have same : ((.ok (some (1#u64, encoded)), result.1.2), result.2) = result := by rw [← reply]
    exact same.symm ▸ built
  obtain ⟨sourceReceipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt
    sharedTag hmac created handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload)
      1#u64 encoded accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  obtain ⟨_token, _response, _row, _responseRead, _responsePin, _ephemeral, _kem, extension⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.build_fields sharedTag hmac created handle
      (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) 1#u64 encoded
      accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  have acceptSuccess : ((.ok (some handle), accepted.1.2), accepted.2) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.accept packet))).run bundled.1.2).run bundled.2) := by
    have same : ((.ok (some handle), accepted.1.2), accepted.2) = accepted := by rw [← acceptedReply]
    exact same.symm ▸ acceptCall
  have receipt := RegistrationNativePlatformPublicAdapterRecordReachabilityBuildTokenAux.accept_receipt sharedTag hmac created packet bundled.1.2 accepted.1.2 bundled.2 accepted.2
    handle sourceReceipt.cut.token owner oneTime (RegistrationNativeWorldCache.cache result.1.2) consumed sourceReceipt.row extension tuple acceptSuccess
  have ownersAfterAccept := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept sharedTag hmac
    created packet bundled.1.2 bundled.2 accepted acceptCall
  have ownersAfterBuild := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build sharedTag hmac
    created handle (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) accepted.1.2 accepted.2 result built
  have initFields := (RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.accept_init_fields
    sharedTag hmac created packet bundled.1.2 accepted.1.2 bundled.2 accepted.2 handle sourceReceipt.cut.token
      consumed sourceReceipt.row acceptSuccess).trans rawFields
  have origin := RegistrationAd.server_ad_origin sourceReceipt.cut.current.control sourceReceipt.cut.pinned
    (if sourceReceipt.cut.occupied then .Occupied else .Available) sourceReceipt.cut.token.agreement
    sourceReceipt.cut.plaintext sourceReceipt.cut.pendingAd sourceReceipt.selected
  have pendingFields := (congrArg (fun binding : session.RegistrationBinding => binding.init_fields) origin.2.1).trans initFields
  have acceptPin := (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedFrame.query sharedTag hmac created credential
    (.inr (.accept packet)) trivial bundled.1.2 bundled.2 accepted acceptCall).2.1
  have pinned := sourceReceipt.cut.pinCalled
  rw [RegistrationNativePlatformSourceBuild.pin_exact] at pinned
  simp only [StateT.run_pure, mem_support_pure_iff] at pinned
  have pinnedEq : sourceReceipt.cut.pinned = sourceReceipt.cut.current.pin := by
    simpa only [RustM.ok.injEq, Option.some.injEq] using congrArg (fun result => result.1.1) pinned
  have taken := sourceReceipt.cut.tokenTaken
  simp only [RegistrationServerSdkSource.take, sourceReceipt.row, Prod.mk.injEq] at taken
  have currentPin : sourceReceipt.cut.current.pin = accepted.1.2.server.pin :=
    (congrArg RegistrationServerFrontendCompiler.State.pin taken.2).symm
  have pinEq := pinnedEq.trans (currentPin.trans acceptPin)
  have worldAccept := accept_world_owners sharedTag hmac created raw packet bundled.1.2 accepted.1.2
    bundled.2 accepted.2 handle read acceptSuccess
  have worldBuild := build_world_owners sharedTag hmac created handle
    (some RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload) 1#u64 encoded
      accepted.1.2 result.1.2 accepted.2 result.2 buildCall
  refine ⟨{
    encoded := encoded, response := sourceReceipt.response, owner := owner, pending := pending,
    oneTime := oneTime, token := sourceReceipt.cut.token, current := sourceReceipt.cut.current.control,
    pin := sourceReceipt.cut.pinned, availability := if sourceReceipt.cut.occupied then .Occupied else .Available,
    application := sourceReceipt.cut.plaintext, initial := sourceReceipt.cut.initial, hashed := sourceReceipt.hashed,
    beforeRecord := (sourceReceipt.cut.reserved.world, sourceReceipt.cut.reservePlatform),
    afterRecord := (sourceReceipt.current, sourceReceipt.platform), pendingAd := sourceReceipt.cut.pendingAd,
    adDigest := sourceReceipt.digest, server := sourceReceipt.server, peer := sourceReceipt.storedPeer,
    reply := rfl, decoded := sourceReceipt.decoded, found := ?_, phase := phase, initFields := initFields,
    started := ⟨sourceReceipt.cut.pendingAd, RegistrationAuthenticationShared.digestArray sourceReceipt.digest, sourceReceipt.selected, sourceReceipt.resumed⟩,
    fields := sourceReceipt.fields, trace := sourceReceipt.trace, adResumed := sourceReceipt.resumed,
    adCached := sourceReceipt.cached, recordCache := sourceReceipt.cacheExtension, pendingFields := pendingFields,
    adStarted := sourceReceipt.selected, payload := (Option.some.inj sourceReceipt.cut.applicationSome).symm,
    matched := by simpa only [pinEq] using receipt, ready := ?_, installed := sourceReceipt.installed,
    peerFound := sourceReceipt.peerFound, kernel := sourceReceipt.kernel }⟩
  · rw [ownersAfterBuild, ownersAfterAccept]
    simpa only [emptyOwners, List.length_nil] using found
  · change result.1.2.server.world.world.1.owners[owner.worldOwner]? = _
    rw [worldBuild, worldAccept]
    exact worldReady

/-- Every supported outcome of the actual honest registration prefix supplies its complete same-run Build receipt. -/
theorem build_receipt (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    BuildReceiptClaim (n := n) sharedTag hmac bounds := by
  intro created result supported
  unfold createdOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, continued⟩ := supported
  obtain ⟨initial, rfl, owned, owners, consumed, counter, matching, selected, found, vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at continued
  obtain ⟨ordinary, called, returned⟩ := continued
  obtain ⟨createdEq, resultEq⟩ := Prod.mk.inj (Option.some.inj returned)
  subst created
  subst result
  have projected : ((ordinary.1.1.1, ordinary.1.2), ordinary.2) ∈ support
      (((simulateQ (implementation sharedTag hmac initial.created initial.credential)
        (RegistrationNativeRawAdapter.compile wire (simulateQ (core .P)
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId)))).run
            initial.state).run ()) := by
    rw [← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.ordinary sharedTag hmac initial.created initial.credential bounds .P
      (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state (),
      support_map]
    exact Set.mem_image_of_mem _ called
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.compiled, simulateQ_map, StateT.run_map, StateT.run_map,
    support_map] at projected
  obtain ⟨typed, typedCall, typedEq⟩ := projected
  have value : RegistrationNativeRawAdapter.responseOption typed.1.1 = ordinary.1.1.1 := congrArg (fun entry => entry.1.1) typedEq
  have state : typed.1.2 = ordinary.1.2 := congrArg (fun entry => entry.1.2) typedEq
  rw [owned] at typedCall
  obtain ⟨encoded, reply, _current, _peer, _server, _installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildFlow.success sharedTag hmac initial.created
      (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId payload
      RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.payload_length
      initial.state consumed counter matching selected found vacant () typed typedCall
  obtain ⟨receipt⟩ := typed_receipt sharedTag hmac initial.created
    (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId
    initial.state consumed owners () typed encoded reply typedCall ordinary.1.1.2
  have publicEq : some (⟨encoded, 1#u64⟩ : Response) = ordinary.1.1.1 := by
    rw [← value, reply]
    rfl
  have platform := congrArg (fun entry => entry.2) typedEq
  have exactResult : (((some (⟨encoded, 1#u64⟩ : Response), ordinary.1.1.2), typed.1.2), typed.2) = ordinary := by
    apply Prod.ext
    · apply Prod.ext
      · exact Prod.ext publicEq rfl
      · exact state
    · exact platform
  exact exactResult ▸ ⟨receipt⟩

#guard_full_output_values build_receipt includes [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.source_receipt, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.bundle_init_fields, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux.accept_init_fields, create_world_ready, bundle_world_ready, accept_world_owners, build_world_owners]
#guard_full_output_values build_receipt excludes [RegistrationNativeAdInitFields.same_request_fields, RegistrationAdHashAgreement.init_fields_from_cache]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceiptClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceiptClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
