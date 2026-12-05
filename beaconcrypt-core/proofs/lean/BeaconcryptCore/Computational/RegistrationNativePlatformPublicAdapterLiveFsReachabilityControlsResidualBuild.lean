-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownStartup
/-! The Server side of the registered session on the honest fixture: which World Server object the actual startup installs, and what the actual Build does to it. Startup installs the imported Server of the created construction, so the World Server's outer sender ID is the created Server's metadata sender. The actual source Build (take the token, select the pin, check occupancy, hash the associated data, reserve, then run the first record, publish and install) keeps the World Server's sender. The peer it installs stores, as its metadata, the associated data of the Build's initial key-schedule binding. Both facts are read off the same Build receipt (`SourceReceipt`) that the accepted Finish proofs use. Nothing here adds a premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source credential material platform allocator ed)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePeer reserveFrame reservePackets erased)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceiptAux (SourceReceipt)
attribute [local instance] material platform allocator ed sealing

variable {n : Nat}
local notation "Native" => RegistrationNativeExperiment.State n Unit source
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "owned" => RegistrationNativeMldsa.owned source credential

private theorem sampled_server {α : Type} (work : ProbComp α) (world : PqxdhRecordLiftWorld.State n)
    (result : α × PqxdhRecordLiftWorld.State n)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run world)) :
    result.2.server = world.server := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, _called, rfl⟩ := reached
  rfl

/-- Every supported successful actual startup installs the imported Server of its own created construction as the World Server. -/
theorem start_server {ι KemSK : Type} {base : OracleSpec ι} (generic : PqxdhServerAuthExperiment.Setup base KemSK)
    (mlSource : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK mlSource)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start generic mlSource ensureInit identityIndex serverKeyId)) :
    initial.state.server.world.world.1.server = some (PqxdhRecordLiftWorld.importedServer initial.created) := by
  simp only [RegistrationNativeExperiment.start, mem_support_bind_iff] at supported
  obtain ⟨constructed, constructorSupport, continued⟩ := supported
  have constructorServer := sampled_server _ _ constructed constructorSupport
  cases constructor : constructed.1.1 with
  | none => simp only [constructor, mem_support_pure_iff, reduceCtorEq] at continued
  | some created =>
    simp only [constructor, mem_support_bind_iff] at continued
    obtain ⟨generated, generationSupport, continued⟩ := continued
    have generationServer := sampled_server _ _ generated generationSupport
    cases generation : generated.1 with
    | none => simp only [generation, mem_support_pure_iff, reduceCtorEq] at continued
    | some credential =>
      simp only [generation] at continued
      rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.frontend_start] at continued
      simp only [pure_bind, mem_support_pure_iff, Option.some.injEq] at continued
      cases continued
      change (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.installWorld created generated.2).server = _
      have vacant : generated.2.server = none := generationServer.trans constructorServer
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.installWorld, vacant]

private theorem pure_apply {S A : Type} (value : A) (before : S) :
    (pure value : StateT S ProbComp A) before = pure (value, before) := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- A successful installation of a known kernel keeps the World Server's sender and stores the binding's associated data as the peer metadata (re-derived from the private `FinishReceiptAux.capability_known`). -/
private theorem install_known (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding)
    (kernel : ratchet.concrete.ConcreteRatchetKernel) (before after : RegistrationServerRootCompiler.Local n)
    (previous next : Unit) (selected : PqxdhRecordLiftWorld.Server) (found : before.world.1.server = some selected)
    (supported : ((true, after), next) ∈ support
      (((RegistrationNativePlatformServerCompletion.capability coins (.installServer key binding (.known kernel))).run before).run previous)) :
    ∃ server peer, after.world.1.server = some server ∧ server.sender = selected.sender ∧
      server.records.server.peers key = some peer ∧ peer.metadata = binding.associatedData := by
  unfold RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformServerCompletion.liftNative
    RegistrationWorldServerCompletion.capability PqxdhRecordLiftWorld.effects PqxdhRecordLiftWorld.capability at supported
  dsimp only [StateT.run, PqxdhRecordLiftWorld.chargeEffect] at supported
  cases present : before.world.1.server with
  | none => rw [present] at found; cases found
  | some server =>
    rw [present] at found
    cases found
    simp only [PqxdhRecordLiftWorld.installServer, StateT.run, present, PqxdhRecordLiftWorld.Unused] at supported
    split at supported
    next vacant =>
      simp only [PqxdhRecordLiftWorld.resolve, PqxdhRecordLiftWorld.markUsed, pure_apply,
        pure_bind, map_pure, simulateQ_pure, mem_support_pure_iff, Prod.mk.injEq] at supported
      obtain ⟨⟨_reply, same⟩, _platform⟩ := supported
      rw [same]
      exact ⟨_, _, rfl, rfl, Function.update_self key _ _, rfl⟩
    next refused => simp [pure_apply, simulateQ_pure] at supported

/-- Successful source installation keeps the World Server's sender and stores the published binding's associated data as the metadata of the installed peer (re-derived from the private `FinishReceiptAux.install_contents`). -/
private theorem install_contents (control : pqxdh.ServerState)
    (published : registration.PublishedServerResponse (alloc.vec.Vec U8))
    (completed : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : RegistrationServerRootCompiler.Local n) (previous next : Unit)
    (selected : PqxdhRecordLiftWorld.Server) (found : before.world.1.server = some selected)
    (supported : ((.ok (.Ok completed), after), next) ∈ support
      (((RegistrationNativePlatformServerCompletion.installWith
        (RegistrationNativePlatformServerCompletion.capability coins) control published).run before).run previous)) :
    ∃ server peer, after.world.1.server = some server ∧ server.sender = selected.sender ∧
      server.records.server.peers completed.key_id = some peer ∧ peer.metadata = published.binding.associated_data := by
  obtain ⟨admission, began, retained⟩ := PeerOwnership.peer_insert_begin_retains control published
  unfold RegistrationNativePlatformServerCompletion.installWith at supported
  rw [began] at supported
  cases admission with
  | Err prior =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
  | Ok pending =>
    simp only [RegistrationNativePlatformServerCompletion.continueResult,
      PeerOwnership.peer_insert_request, RegistrationNativePlatformServerCompletion.continueWith,
      PeerOwnership.peer_insert_parts, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨inserted, called, returned⟩ := supported
    rw [PeerOwnership.publication_finish] at returned
    cases answer : inserted.1.1 with
    | false =>
      simp only [answer, Bool.false_eq_true, ite_false, StateT.run_pure, mem_support_pure_iff] at returned
      cases returned
    | true =>
      simp only [answer, ite_true, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq,
        RustM.ok.injEq, core.result.Result.Ok.injEq] at returned
      obtain ⟨⟨same, state⟩, _platform⟩ := returned
      have capCall : ((true, inserted.1.2), inserted.2) ∈ support
          (((RegistrationNativePlatformServerCompletion.capability coins (.installServer pending.peer.binding.assigned_key_id
            (PqxdhRecordLiftInterface.PeerBinding.ofSession pending.peer.binding) (.known pending.peer.ratchet))).run before).run previous) := by
        have exactInner : ((true, inserted.1.2), inserted.2) = inserted := by rw [← answer]
        exact exactInner.symm ▸ called
      obtain ⟨server, storedPeer, present, sender, stored, metadata⟩ :=
        install_known _ _ _ before inserted.1.2 previous inserted.2 selected found capCall
      refine ⟨server, storedPeer, ?_, sender, ?_, ?_⟩
      · rw [state]; exact present
      · rw [same]; exact stored
      · exact metadata.trans (congrArg session.SessionBinding.associated_data retained.2.2.1)

/-- One supported actual source completion (first record, publication, installation) keeps the World Server's sender, and the installed peer's metadata is the associated data of the completion's initial key-schedule binding. -/
theorem finish_server (sharedTag : RootOutput) (hmac : HmacSha512)
    (control : pqxdh.ServerState) (initial : registration.ServerInitialKdf)
    (published : peer.PublishedPeer (alloc.vec.Vec U8))
    (before after : RegistrationServerRootCompiler.Local n) (previous next : Unit)
    (selected : PqxdhRecordLiftWorld.Server) (found : before.world.1.server = some selected)
    (supported : ((.ok (.Ok published), after), next) ∈ support
      (((RegistrationNativePlatformSourceBuild.finishSource coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire)
        (RegistrationNativePlatformSourceSeal.sealing coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation)
        (RegistrationNativePlatformSourceSeal.hash coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) erased)
        owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets) control initial).run before).run previous)) :
    ∃ server peer, after.world.1.server = some server ∧ server.sender = selected.sender ∧
      server.records.server.peers published.key_id = some peer ∧ peer.metadata = initial.binding.associated_data := by
  obtain ⟨hashed, current, platform, recorded, ⟨trace⟩, continued⟩ := RegistrationNativePlatformSourceBuildCut.successful
    coins (setup sharedTag hmac) (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased
    owned helper (RegistrationNativePlatformConcreteSource.writer reservePackets) control initial published before after previous next supported
  have recordFrame : current.world.1.server = before.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.record coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec wire) keyView () allocation erased helper initial before previous _ platform recorded
  have binding := (RegistrationNativeServerContents.path_contents initial hashed trace.path).1
  simp only [RegistrationNativePlatformSourceBuildCut.afterRecord, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedAt, installed⟩ := continued
  cases reply : publication.1.1 with
  | fail error | div =>
    simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
    cases installed
  | ok optional => cases optional with
    | Err prior =>
      simp only [reply, RegistrationNativePlatformServerCompletion.continueResult, StateT.run_pure, mem_support_pure_iff] at installed
      cases installed
    | Ok pending =>
      have original : ((.ok (.Ok pending), publication.1.2), publication.2) ∈ support
          (((RegistrationNativePlatformServerPublication.program (RegistrationNativePlatformServerCompletion.outgoing coins owned)
            (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)) hashed).run current).run platform) := by
        have same : ((.ok (.Ok pending), publication.1.2), publication.2) = publication := by rw [← reply]
        exact same.symm ▸ publishedAt
      have publicationFrame : publication.1.2.world.1.server = current.world.1.server :=
        RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication coins owned
          (RegistrationNativePlatformConcreteSource.writer reservePackets) hashed current platform publication.1 publication.2 publishedAt
      have packed : (.ok (.Ok pending), (publication.1.2, publication.2)) ∈ support
          ((RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerPublication.program
            (RegistrationNativePlatformServerCompletion.outgoing coins owned)
            (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets)) hashed)).run (current, platform)) := by
        simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map]
        exact ⟨((.ok (.Ok pending), publication.1.2), publication.2), original, rfl⟩
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packed
      have fields := (RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
        (fun query => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformServerCompletion.outgoing coins owned query))
        (fun view => RegistrationNativePlatformPackedState.pack (RegistrationNativePlatformSourceBuild.encode (RegistrationNativePlatformConcreteSource.writer reservePackets) view))
        hashed pending (current, platform) (publication.1.2, publication.2) packed).2.1
      obtain ⟨server, storedPeer, present, sender, stored, metadata⟩ := install_contents control pending published
        publication.1.2 after publication.2 next selected (publicationFrame.trans (recordFrame.trans found))
        (by simpa only [reply, RegistrationNativePlatformServerCompletion.continueResult] using installed)
      refine ⟨server, storedPeer, present, sender, stored, ?_⟩
      rw [metadata, fields]
      exact congrArg session.CompletedRegistrationBinding.associated_data binding

private theorem ad_hash_normal (pending : registration.ServerAdHash) (request : registration.HashRequest)
    (requested : pending.request = .ok request) :
    RegistrationNativePlatformServerCompletion.adHash (n := n) (Auxiliary := RegistrationServerRoleBackend.State) (m := StateT Unit ProbComp) coins pending =
      (fun digest => pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest))) <$>
        RegistrationNativePlatformServerCompletion.capability (n := n) (Auxiliary := RegistrationServerRoleBackend.State) coins (.hash (RegistrationInputs.hashBytes request)) := by
  unfold RegistrationNativePlatformServerCompletion.adHash RegistrationNativePlatformServerCompletion.adHashWith
    RegistrationServerAdHash.runWith
  rw [requested]
  simp only [bind_pure_comp, Functor.map_map]

/-- The actual associated-data hash of the SDK Build keeps the World Server (re-derived from the private `LiveDisclosureControlSdkBuild.ad_hash_shape`). -/
private theorem ad_hash_server (pending : registration.ServerAdHash) (before : Server) (previous : Unit)
    (result : (RustM (core.result.Result registration.ServerInitialKdf pqxdh.ServerState) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.nativeAdHash coins pending).run before).run previous)) :
    result.1.2.world.world.1.server = before.world.world.1.server := by
  obtain ⟨request, requested⟩ : ∃ request, pending.request = .ok request := ⟨_, rfl⟩
  simp only [RegistrationNativePlatformCompletionSdk.nativeAdHash, RegistrationNativePlatformServerSdk.adHash,
    RegistrationNativePlatformServerSdk.world, ad_hash_normal pending request requested,
    StateT.run, map_apply, Functor.map_map, support_map] at supported
  obtain ⟨inner, called, same⟩ := supported
  have actual := RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called
  simp only [RegistrationWorldServerCompletion.capability, StateT.run, support_map] at actual
  obtain ⟨effect, reached, stateEq⟩ := actual
  have kept := (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.world.world.1
    (.inr (.hash (RegistrationInputs.hashBytes request))) trivial before.world.world.1 effect
    ⟨rfl, fun _ _ _ present => present⟩ reached).1
  simpa only [← same, Prod.map, id_eq, ← stateEq] using kept

/-- The actual occupancy check of the SDK Build keeps the World Server. -/
private theorem present_server (keyId : U64) (before : Server) (previous : Unit)
    (result : (Bool × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.nativePresent coins keyId).run before).run previous)) :
    result.1.2.world.world.1.server = before.world.world.1.server := by
  simp only [RegistrationNativePlatformCompletionSdk.nativePresent, RegistrationNativePlatformServerSdk.world,
    RegistrationNativePlatformServerCompletion.capability, RegistrationNativePlatformServerCompletion.liftNative,
    RegistrationWorldServerCompletion.capability, PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability,
    StateT.run, simulateQ_pure, map_pure] at supported
  subst result
  rfl

/-- On the Build receipt of every supported actual typed Build whose starting World Server is `selected`, the installed World Server keeps the sender of `selected`, and the installed peer's metadata is the associated data of the Build's initial key-schedule binding. -/
theorem source_server (sharedTag : RootOutput) (hmac : HmacSha512)
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : Native) (previous next : Unit)
    (receipt : SourceReceipt sharedTag hmac handle application assigned raw before after previous next)
    (selected : PqxdhRecordLiftWorld.Server) (found : before.server.world.world.1.server = some selected) :
    receipt.server.sender = selected.sender ∧ receipt.storedPeer.metadata = receipt.cut.initial.binding.associated_data := by
  have taken := receipt.cut.tokenTaken
  simp only [RegistrationServerSdkSource.take, receipt.row, Prod.mk.injEq] at taken
  have currentServer : receipt.cut.current.world.world.1.server = some selected := by
    rw [← taken.2]
    exact found
  have pinned := receipt.cut.pinCalled
  rw [RegistrationNativePlatformSourceBuild.pin_exact] at pinned
  simp only [StateT.run_pure, mem_support_pure_iff] at pinned
  have pinnedState : receipt.cut.pinnedState = receipt.cut.current := congrArg (fun result => result.1.2) pinned
  have locatedServer := present_server receipt.cut.keyId receipt.cut.pinnedState receipt.cut.pinPlatform _
    receipt.cut.occupancyCalled
  have hashedServer := ad_hash_server receipt.cut.pendingAd receipt.cut.located receipt.cut.lookupPlatform _
    receipt.cut.adHashCalled
  have reservedEq : receipt.cut.reserved = receipt.cut.hashed := by
    have called := receipt.cut.reserveCalled
    simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at called
    obtain ⟨inner, _called, same⟩ := called
    exact (congrArg (fun result => result.1.2) same).symm
  have reservedServer : receipt.cut.reserved.world.world.1.server = some selected := by
    rw [reservedEq]
    exact hashedServer.trans (locatedServer.trans ((congrArg (fun state : Server => state.world.world.1.server) pinnedState).trans currentServer))
  obtain ⟨server, storedPeer, installed, sender, stored, metadata⟩ := finish_server sharedTag hmac
    receipt.cut.current.control receipt.cut.initial receipt.cut.published receipt.cut.reserved.world receipt.cut.completed
    receipt.cut.reservePlatform next selected reservedServer receipt.cut.finishCalled
  have afterServer : after.server.world.world.1.server = receipt.cut.completed.world.1.server :=
    congrArg (fun state : Server => state.world.world.1.server) receipt.cut.afterExact
  have serverEq : receipt.server = server :=
    Option.some.inj (receipt.installed.symm.trans (afterServer.trans installed))
  subst serverEq
  have peerEq : receipt.storedPeer = storedPeer := by
    rw [receipt.cut.assignedExact] at stored
    exact Option.some.inj (receipt.peerFound.symm.trans stored)
  subst peerEq
  exact ⟨sender, metadata⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.start_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.start_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.finish_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.finish_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.source_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsResidualBuild.source_server
