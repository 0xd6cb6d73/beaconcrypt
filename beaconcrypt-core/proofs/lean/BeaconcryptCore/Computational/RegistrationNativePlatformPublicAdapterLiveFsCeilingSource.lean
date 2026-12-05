-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorBuildStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageCarrier
/-! Sending-counter ceilings through the two installing source callbacks and the maintained source Carrier. A source ceiling `c` says that every current source record kernel (every Server peer and every established Beacon, `LiveDisclosure.kernel`) has a sending counter of at most `c`. The actual source Build keeps every earlier peer and every Beacon and installs its new peer at its own post-registration kernel, whose counter is exactly one (`LiveDisclosureBirthFloor.server_counter`); the actual source Finish keeps the Server and every other Beacon and installs the selected Beacon at its own first-record kernel, whose counter is zero (`LiveDisclosureLineageKernels.beacon`); refused Build and Finish keep every kernel. Hence both keep every ceiling of at least one. The maintained Carrier identifies every source record kernel with its native World kernel and every established World slot with a Beacon index, so ceilings transport in both directions. These are operational facts of the source; no root, kernel or whole-run equality is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
open RegistrationNativePlatformSdkReification (Backend)
open AdapterPublicServerBuildBody (Server)
open AdapterPublicServerBuildTrace (Publication)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
open RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld (WorldCeiling)
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "codec" => RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "allocation" => RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
local notation "helper" => RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
local notation "State" => RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P
local notation "Objects" => RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R
local notation "PhysicalM" => StateT (Backend n KemSK) (StateT P ProbComp)

/-- Every current peer kernel of a source Server has sending counter at most `ceiling`. -/
def ServerCeiling (views : AdapterPublicWrapperStorage.Views) (ceiling : Nat) (current : Server) : Prop :=
  ∀ identifier kernel, ((views.peer current.known_ids identifier).bind
    (fun remote => remote.peer.ratchet.refined.kernel)) = some kernel →
      kernel.refined.control.send_sequence.val ≤ ceiling

/-- Every current source record kernel has sending counter at most `ceiling`. -/
def SourceCeiling (views : AdapterPublicWrapperStorage.Views) (ceiling : Nat) (objects : Objects) : Prop :=
  ∀ owner kernel, RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some kernel →
    kernel.refined.control.send_sequence.val ≤ ceiling

variable (credential : RegistrationNativeMldsa.Credential source)
local notation "implementation" => RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
  coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
  (RegistrationNativeMldsa.owned source credential) writer originalContainers

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem build_program {Log : Type} (note : Stage → Log) (self : Server)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (data : core.option.Option (Slice U8)) (publication : Option Publication)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : Server)
    (before after : (Backend n KemSK × List Log) × P)
    (supported : ((publication, .ok (.Some response, current)), after) ∈ support
      ((simulateQ (implementation note configuration.view)
        (RegistrationNativePlatformPublicAdapterBuildProgram.program self token data)).run before))
    (ceiling : Nat) (birth : 1 ≤ ceiling)
    (prior : ServerCeiling configuration.views ceiling self) :
    ServerCeiling configuration.views ceiling current := by
  obtain ⟨cut, published, pending, installPlatform, _publishedEq, _insertBegan, born, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.program_rooted
      coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
      (RegistrationNativeMldsa.owned source credential) writer originalContainers note configuration.view
      self token data publication response current before after supported
  have preserved := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildPeers.reserve_map configuration credential note _ publication response current self before after cut
  obtain ⟨publicKey, parsed⟩ := RegistrationNativePlatformPublicAdapterPinArrays.parsed configuration.view configuration.pins
    pending.peer.binding.beacon_identity_public_key
  have peerMap := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard
    configuration.views cut.selected pending publicKey parsed (configuration.peerInstall cut.selected pending publicKey)
    response current installPlatform after.2 installed
  have bornCounter := RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloor.server_counter
    setup.source token.registration.agreement.root pending.peer.ratchet born
  intro identifier kernel found
  rw [peerMap.2] at found
  by_cases same : identifier = response.kid
  · subst identifier
    simp only [Function.update_self, Option.bind_some, AdapterPublicServerInstall.remote] at found
    cases Option.some.inj found
    rw [bornCounter]
    exact birth
  · rw [Function.update_of_ne same, preserved] at found
    exact prior identifier kernel found

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem build_active (token : beaconcrypt_public_wrapper.server.RegistrationOutput) (data : core.option.Option (Slice U8))
    (before : State) (response : PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some response, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active coins setup codec configuration.keyView
        configuration.sealFailure allocation helper configuration.erased writer configuration.view configuration.views originalContainers token data before))
    (ceiling : Nat) (birth : 1 ≤ ceiling)
    (prior : ServerCeiling configuration.views ceiling before.server) :
    ServerCeiling configuration.views ceiling objects.server := by
  simp only [RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.active, support_map] at supported
  obtain ⟨⟨⟨⟨publication, reply⟩, ⟨primitiveAfter, eventsAfter⟩⟩, platformAfter⟩, called, same⟩ := supported
  cases reply with
  | fail error =>
    have returned := congrArg Prod.fst same
    change RustM.fail error = RustM.ok (some response, objects) at returned
    cases returned
  | div =>
    have returned := congrArg Prod.fst same
    change RustM.div = RustM.ok (some response, objects) at returned
    cases returned
  | ok word =>
    rcases word with ⟨optional, current⟩
    cases optional with
    | none =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have impossible := congrArg Prod.fst returned
      change none = some response at impossible
      cases impossible
    | some sourceResponse =>
      have returned := RustM.ok.inj (congrArg Prod.fst same)
      have serverEq : current = objects.server := congrArg (fun result => result.2.server) returned
      let owned := configuration.view.mldsa (platform.arcView before.server.identity).mldsa_identity
      have packed : ((publication, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureBuildComplete.handler
            coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
            (RegistrationNativeMldsa.owned source owned) writer originalContainers RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage configuration.view)
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1)) := by
        change ((publication, .ok (.Some sourceResponse, current)), ((primitiveAfter, eventsAfter), platformAfter)) ∈ support
          ((simulateQ (fun query => RegistrationNativePlatformPackedState.pack
            (RegistrationNativePlatformPublicAdapterBuildProgramStages.physical RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage
              coins setup codec configuration.keyView configuration.sealFailure allocation helper configuration.erased
              (RegistrationNativeMldsa.owned source owned) writer configuration.view originalContainers query))
            (RegistrationNativePlatformPublicAdapterBuildProgram.program before.server token data)).run
            ((before.backend.1, before.backend.2.2), before.backend.2.1))
        rw [← RegistrationNativePlatformPackedState.simulate_pack]
        exact (RegistrationNativePlatformRawFrame.joint_support _ _ _ _ _ _).mpr called
      have bounded := build_program configuration owned
        RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage before.server token data publication sourceResponse current
        ((before.backend.1, before.backend.2.2), before.backend.2.1) ((primitiveAfter, eventsAfter), platformAfter) packed ceiling birth prior
      rw [serverEq] at bounded
      exact bounded

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem build_server (before : State) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload))
    (ceiling : Nat) (birth : 1 ≤ ceiling)
    (prior : ServerCeiling configuration.views ceiling before.server) :
    ServerCeiling configuration.views ceiling objects.server := by
  cases reply with
  | some response =>
    unfold RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.run at supported
    cases selected : before.tokens handle with
    | none => simp [selected] at supported
    | some token =>
      simp only [selected] at supported
      cases converted : RegistrationNativeRawAdapter.application (payload.map TranscriptAuthParts.absSlice) with
      | none => simp [converted] at supported
      | some application =>
        rw [converted] at supported
        exact build_active configuration token (.Some application)
          (RegistrationNativePlatformPublicAdapterStore.move before handle) response objects backend supported ceiling birth prior
  | none =>
    have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildNone.operation
      configuration before handle payload objects backend supported
    intro identifier kernel found
    rw [kept] at found
    exact prior identifier kernel found

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every supported configured source Build keeps every source ceiling of at least one: earlier peers and all Beacons are retained and the new peer is installed at counter one. -/
theorem build (before : State) (handle : Nat) (payload : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterBuildLoggedPhysical.operation configuration before handle payload))
    (ceiling : Nat) (birth : 1 ≤ ceiling)
    (prior : SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    SourceCeiling configuration.views ceiling objects := by
  have server := build_server configuration before handle payload reply objects backend supported ceiling birth
    (fun identifier kernel found => prior (.serverPeer identifier) kernel found)
  have beacons := RegistrationNativePlatformPublicAdapterLiveDisclosureBuildFrame.operation
    configuration before handle payload reply objects backend supported
  intro owner kernel found
  cases owner with
  | serverPeer identifier => exact server identifier kernel found
  | beacon index =>
    apply prior (.beacon index) kernel
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, beacons,
      RegistrationNativePlatformPublicAdapterSourceRuntime.objects] using found

omit [FrameDispatchFallback.Operations] in
private theorem finish_success (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (before : State) (index : Nat) (input : Slice U8)
    (application : Pqxdh.Bytes) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (some application, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input)) :
    ∃ (self : beaconcrypt_public_wrapper.beacon.Beacon) (initial : registration.BeaconInitialKdf) (completed : registration.CompletedBeacon),
      RawCtxSourceChainHandles.nativeKernel setup.source id <$>
        RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon initial.agreement.root = .ok completed.kernel ∧
      objects = {RegistrationNativePlatformPublicAdapterSourceRuntime.objects before with
        beacons := Function.update before.beacons index
          (some {self with
            identity_key_kid := completed.binding.assigned_key_id
            state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩})} := by
  unfold RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation
    RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.run at supported
  cases selected : before.beacons index with
  | none =>
    simp only [selected, map_pure, mem_support_pure_iff] at supported
    have impossible : (some application : Option Pqxdh.Bytes) = none :=
      congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst supported))
    cases impossible
  | some self =>
    simp only [selected, Functor.map_map, support_map] at supported
    obtain ⟨⟨⟨reply, backendAfter⟩, platformAfter, events⟩, called, same⟩ := supported
    cases reply with
    | fail error =>
      have impossible := congrArg Prod.fst same
      change RustM.fail error = RustM.ok (some application, objects) at impossible
      cases impossible
    | div =>
      have impossible := congrArg Prod.fst same
      change RustM.div = RustM.ok (some application, objects) at impossible
      cases impossible
    | ok word =>
      rcases word with ⟨optional, current⟩
      cases optional with
      | none =>
        have impossible := congrArg Prod.fst (RustM.ok.inj (congrArg Prod.fst same))
        change none = some application at impossible
        cases impossible
      | some plaintext =>
        have returned := RustM.ok.inj (congrArg Prod.fst same)
        have objectEq : RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterStore.beacon before index current
              (RegistrationNativePlatformPublicAdapterPhysicalBackend.persistent (backendAfter, platformAfter, events))) = objects :=
          congrArg Prod.snd returned
        obtain ⟨initial, completed, actual, _positioned, _stageEq, stored, _bytes⟩ :=
          RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.body_success configuration created
            RegistrationNativePlatformPublicAdapterSourceEvents.Event.stage self input plaintext current
            before.backend.1 backendAfter before.backend.2.1 platformAfter before.backend.2.2 events called
        refine ⟨self, initial, completed, actual, ?_⟩
        rw [stored] at objectEq
        exact objectEq.symm

omit [FrameDispatchFallback.Operations] in
/-- Every supported configured source Finish keeps every source ceiling: the Server and other Beacons are retained, the selected Beacon is installed at counter zero, and refusal keeps every kernel. -/
theorem finish (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (before : State) (index : Nat) (input : Slice U8)
    (reply : Option Pqxdh.Bytes) (objects : Objects)
    (backend : Backend n KemSK × (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P))
    (supported : (.ok (reply, objects), backend) ∈ support
      (RegistrationNativePlatformPublicAdapterFinishLoggedPhysical.operation configuration created before index input))
    (ceiling : Nat)
    (prior : SourceCeiling configuration.views ceiling (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before)) :
    SourceCeiling configuration.views ceiling objects := by
  cases reply with
  | none =>
    have kept := RegistrationNativePlatformPublicAdapterLiveDisclosureFinishSourceStep.operation_none_kernel
      configuration created before index input objects backend supported
    intro owner kernel found
    rw [kept owner] at found
    exact prior owner kernel found
  | some application =>
    obtain ⟨self, initial, completed, actual, objectsEq⟩ :=
      finish_success configuration created before index input application objects backend supported
    have counter : completed.kernel.refined.control.send_sequence = 0#u64 := by
      have projected := congrArg (Functor.map (fun kernel : ratchet.concrete.ConcreteRatchetKernel =>
        kernel.refined.control.send_sequence)) actual
      change RustM.ok (0#u64) = RustM.ok completed.kernel.refined.control.send_sequence at projected
      exact (RustM.ok.inj projected).symm
    subst objectsEq
    intro owner kernel found
    cases owner with
    | serverPeer identifier =>
      exact prior (.serverPeer identifier) kernel found
    | beacon other =>
      by_cases same : other = index
      · subst other
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, Function.update_self, Option.bind_some,
          RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel, Option.some.injEq] at found
        subst kernel
        rw [counter]
        exact Nat.zero_le _
      · apply prior (.beacon other) kernel
        simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel, Function.update_of_ne same,
          RegistrationNativePlatformPublicAdapterSourceRuntime.objects] using found

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Every current native World ceiling holds for the literal current source record kernels under the maintained Carrier. -/
theorem to_source (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (ceiling : Nat) (invariant : WorldCeiling ceiling current.1.server.world.world.1) :
    SourceCeiling views ceiling
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier) := by
  intro owner kernel selected
  have native : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner current.1 = some kernel :=
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source
      view views setup.joint created credential current carrier owner).symm.trans selected
  cases owner with
  | serverPeer identifier =>
    cases present : current.1.server.world.world.1.server with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present] at native
    | some server =>
      cases found : server.records.server.peers identifier with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present, found] at native
      | some peer =>
        have same : peer.kernel = kernel := by
          simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present,
            Option.bind_some, found, Option.map_some, Option.some.injEq] using native
        rw [← same]
        exact invariant.1 server present identifier peer found
  | beacon index =>
    cases found : current.1.beacons[index]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found] at native
    | some owner =>
      have indexed := carrier.indexed index owner found
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found, Option.bind_some, indexed] at native
      cases phase : current.1.server.world.world.1.owners[index]? with
      | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase] at native
      | some actual =>
        cases actual with
        | inactive tag => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase] at native
        | established shell currentKernel =>
          have same : currentKernel = kernel := by
            simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase, Option.some.injEq] using native
          rw [← same]
          exact invariant.2 index shell currentKernel phase

omit primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
/-- Literal source ceilings also bound every native World kernel; every established Beacon slot is covered by the existing allocation invariant. -/
theorem to_world (view : AdapterPublicWrapperState.MaterialView source KemSK) (views : AdapterPublicWrapperStorage.Views)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (current : RegistrationNativeExperiment.State n KemSK source × P)
    (carrier : RegistrationNativePlatformExtractedSdkCarrier.Carrier (R := R) view views setup.joint created credential current)
    (ceiling : Nat)
    (bounded : SourceCeiling views ceiling
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNative.objects view views setup.joint created credential current carrier)) :
    WorldCeiling ceiling current.1.server.world.world.1 := by
  constructor
  · intro server present identifier peer selected
    apply bounded (.serverPeer identifier) peer.kernel
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, present, Option.bind_some, selected, Option.map_some]
  · intro index shell kernel phase
    cases found : current.1.beacons[index]? with
    | none =>
      have outside : current.1.server.world.world.1.owners.length ≤ index := by
        rw [carrier.allocated]
        exact List.getElem?_eq_none_iff.mp found
      have absent : current.1.server.world.world.1.owners[index]? = none := List.getElem?_eq_none_iff.mpr outside
      rw [absent] at phase
      cases phase
    | some owner =>
      apply bounded (.beacon index) kernel
      rw [RegistrationNativePlatformPublicAdapterLiveDisclosureNative.kernel_source view views setup.joint created credential current carrier]
      have indexed := carrier.indexed index owner found
      simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel, found, Option.bind_some, indexed,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.worldKernel, phase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.ServerCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.ServerCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.SourceCeiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.SourceCeiling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingSource.to_world
