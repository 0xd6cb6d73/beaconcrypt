-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlServerStoreAgreement
/-! Build admission uses the same attached physical packet and its own Ready. The original constructor supplies Server presence and an empty peer map; later prefix preservation must carry those exact fields to the reached Build state. No independent initialized-store or vacancy certificate is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
variable {n : Nat}
local notation "raw" => RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup controlTag controlHmac)
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.generator view () 0 0#u64 ()

/-- The same attached packet's own Ready has the actual constructed Server and no installed peer. -/
theorem control_ready_server_fields :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : { value // value ∈ support raw })
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready →
      ∃ selected, ready.initial.state.server.world.world.1.server = some selected ∧
        ∀ key, selected.records.server.peers key = none := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  intro packet ready returned
  obtain ⟨current, actual, _owned, _owners, _pool, _sessions, _consumed, _counter, _matching, _cached, server⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields controlTag controlHmac packet
  exact Option.some.inj (actual.symm.trans returned) ▸
    server.imp (fun _ fields => ⟨fields.1, fields.2.1⟩)

/-- Cold opaque representation restores the same entire source Server store for every rendered root. -/
theorem cold_server_store (initial : RegistrationNativeExperiment.Initial n Unit source)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW crypto root
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (KemSK := Unit)
        (RegistrationNativeKemServerState.project initial.state, ()))).1.1.1.server.world.world.1.server =
      initial.state.server.world.world.1.server := by
  exact congrArg (fun env => env.world.1.server)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.render_coldEnvironmentH crypto root
      (RegistrationNativeKemServerState.project initial.state).server.world)

/-- The same Ready supplies source Server presence and all vacant peers after the exact cold projection. -/
theorem control_cold_server_fields :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (packet : { value // value ∈ support raw })
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      packet.val.1.ready = some ready →
      ∀ (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput),
      ∃ selected,
        (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.projW crypto root
          (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold (KemSK := Unit)
            (RegistrationNativeKemServerState.project ready.initial.state, ()))).1.1.1.server.world.world.1.server = some selected ∧
        ∀ key, selected.records.server.peers key = none := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  intro packet ready returned crypto root
  obtain ⟨selected, found, vacant⟩ := control_ready_server_fields packet ready returned
  exact ⟨selected, (cold_server_store ready.initial crypto root).trans found, vacant⟩

section Raw
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {mlSource : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n mlSource P KemSK E base)
variable (cells : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
variable (index parsed : Nat)

set_option backward.isDefEq.respectTransparency false in
/-- Original raw Create maps only the actual reply and retains the same complete Server store under every cell interpretation. -/
theorem raw_create_server_store (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : StateH n mlSource P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n mlSource P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  rw [raw_create_run, simulateQ_map] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : (Option Nat × List (Option Handle)) × StateH n mlSource P KemSK => serverStoreH point.2)
        fields.2).trans
        (create_server_store cfg edPin mlPin keyId before actual
          (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ fields.1)))

set_option backward.isDefEq.respectTransparency false in
/-- Original raw Bundle preserves the full reached store while retaining its exact source byte conversion and optional reply. -/
theorem raw_bundle_server_store (owner : Nat) (before : StateH n mlSource P KemSK)
    (result : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n mlSource P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.bundle owner)))).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  rw [raw_bundle_run, simulateQ_map] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : (Option Pqxdh.Bytes × List (Option Handle)) × StateH n mlSource P KemSK =>
        serverStoreH point.2) fields.2).trans
        (bundle_server_store cfg owner before actual
          (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ fields.1)))

set_option backward.isDefEq.respectTransparency false in
/-- The actual successfully decoded raw Accept retains its original exposure and complete reached Server store. -/
theorem raw_accept_server_store (encoded : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice encoded) = some packet)
    (before : StateH n mlSource P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n mlSource P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.accept encoded)))).run before))) :
    serverStoreH result.2 = serverStoreH before := by
  rw [raw_accept_run cfg index parsed encoded packet decoded, simulateQ_map] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : (Option Nat × List (Option Handle)) × StateH n mlSource P KemSK => serverStoreH point.2)
        fields.2).trans
        (accept_interpreted_server_store cfg _ index packet cells before actual fields.1))

/-- Three sequential actual raw first-phase calls preserve the same complete store at their own reached states. -/
theorem raw_first_phase_server_store
    (parsedBundle parsedAccept : Nat)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (owner : Nat)
    (encoded : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
      (TranscriptAuthParts.absSlice encoded) = some packet)
    (before createdAfter published after : StateH n mlSource P KemSK)
    (createdReply acceptedReply : Option Nat × List (Option Handle))
    (bundledReply : Option Pqxdh.Bytes × List (Option Handle))
    (created : (createdReply, createdAfter) ∈ support (simulateQ cells
      ((lowH cfg index parsed (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)))
    (bundled : (bundledReply, published) ∈ support (simulateQ cells
      ((lowH cfg index parsedBundle (.inl (.inr (.bundle owner)))).run createdAfter)))
    (accepted : (acceptedReply, after) ∈ support (simulateQ cells
      ((lowH cfg index parsedAccept (.inl (.inr (.accept encoded)))).run published))) :
    serverStoreH after = serverStoreH before :=
  (raw_accept_server_store cfg cells index parsedAccept encoded packet decoded published
    (acceptedReply, after) accepted).trans
    ((raw_bundle_server_store cfg cells index parsedBundle owner createdAfter (bundledReply, published) bundled).trans
      (raw_create_server_store cfg cells index parsed edPin mlPin keyId before (createdReply, createdAfter) created))

end Raw
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- The same attached packet's own constructor fields survive its three actual raw first-phase calls; no store or vacancy promise is supplied. -/
theorem control_prefix_server_fields :
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
    ∀ (physical : { value // value ∈ support raw })
      (ready : AdapterServerConstructorInitialized.Ready n Unit Unit source),
      physical.val.1.ready = some ready →
      ∀ (root : PqxdhSecretInputKdf.RootOutput)
      (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
      (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
      (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) (owner : Nat)
      (encoded : Slice U8) (packet : registration.InitPacket),
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire
        (TranscriptAuthParts.absSlice encoded) = some packet →
      let cfg := controlRuntime ready.initial controlPrepared
      let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())
      let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
        RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
      ∀ (createdAfter published after : StateH n source Unit Unit)
      (createdReply acceptedReply : Option Nat × List (Option Handle))
      (bundledReply : Option Pqxdh.Bytes × List (Option Handle)),
      (createdReply, createdAfter) ∈ support (simulateQ cells
        ((lowH cfg 0 before.1.1.parsedAccepts (.inl (.inr (.create edPin.to_slice mlPin.to_slice keyId)))).run before)) →
      (bundledReply, published) ∈ support (simulateQ cells
        ((lowH cfg 0 createdAfter.1.1.parsedAccepts (.inl (.inr (.bundle owner)))).run createdAfter)) →
      (acceptedReply, after) ∈ support (simulateQ cells
        ((lowH cfg 0 published.1.1.parsedAccepts (.inl (.inr (.accept encoded)))).run published)) →
      ∃ selected, (projW cfg.setup.source root after).1.1.1.server.world.world.1.server = some selected ∧
        ∀ key, selected.records.server.peers key = none := by
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.originalCrypto controlTag controlHmac
  let := RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalLocal controlHmac
  intro physical ready returned root world stop edPin mlPin keyId owner encoded packet decoded
  dsimp only
  intro createdAfter published after createdReply acceptedReply bundledReply created bundled accepted
  let cfg := controlRuntime ready.initial controlPrepared
  let before := cold (KemSK := Unit) (RegistrationNativeKemServerState.project ready.initial.state, ())
  let cells := RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl cfg.setup.source world stop +
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.coins
  have frame := raw_first_phase_server_store cfg cells 0 before.1.1.parsedAccepts
    createdAfter.1.1.parsedAccepts published.1.1.parsedAccepts edPin mlPin keyId owner encoded packet decoded
    before createdAfter published after createdReply acceptedReply bundledReply created bundled accepted
  obtain ⟨selected, found, vacant⟩ := control_cold_server_fields physical ready returned cfg.setup.source root
  exact ⟨selected, (server_store_render cfg.setup.source root before after frame).trans found, vacant⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_ready_server_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.cold_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cold_server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_cold_server_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_create_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_bundle_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_first_phase_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_first_phase_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_server_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_server_fields
