-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEventControls
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! Honest source seed kernels have empty receive caches and send-only evolution preserves them. Actual guarded skipped-key reads therefore refuse until a source receive publishes skipped material. These local facts expose the retained-target-key negative-control continuation obligation; they do not change the final eligibility event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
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
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

open ratchet ratchet.concrete
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendAux (Prefix)

/-- An actually empty receive cache refuses every guarded skipped-material lookup, regardless of its live sender fields. -/
theorem empty_cache_no_skipped (current : ConcreteRatchetKernel)
    (empty : current.refined.control.receive_cache.len.val = 0) (sequence : U64) :
    RawCtxProtocolReveals.skippedKey current sequence = .None := by
  have capacity : current.refined.control.Wf := by
    simp only [ratchet.control.RatchetState.Wf, ratchet.control.SequenceCache.Wf, empty]
    decide
  have missing : ratchet.control.lookup_receive_key current.refined.control sequence = .ok .None :=
    ratchet.control.lookup_receive_key_of_not_mem current.refined.control sequence capacity
      (by simp [ratchet.control.cacheSeqs, empty])
  have direct : ratchet.refined.refined_receive_key current.refined sequence = .ok .None := by
    simp only [ratchet.refined.refined_receive_key, missing, lift, bind_tc_ok]
  exact RustM.ok.inj ((RawCtxProtocolReveals.skipped_exact current sequence).symm.trans direct)

/-- The actual counter constructor starts with no receive-cache entry for any counters and chains. -/
theorem from_counters_empty (sent received : U64) (send receive : ratchet.RatchetChain)
    (current : ConcreteRatchetKernel)
    (formed : ConcreteRatchetKernel.from_counters sent received send receive = .ok current) :
    current.refined.control.receive_cache.len.val = 0 := by
  simp only [ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    ratchet.control.RatchetState.from_counters, ratchet.control.SequenceCache.empty,
    ratchet.refined.empty_material_slots, bind_tc_ok] at formed
  rw [← RustM.ok.inj formed]
  rfl

/-- Both exact source seed kernels have empty receive caches. -/
theorem seed_empty (role : PqxdhRecordLiftInterface.Role) (seed : PqxdhRecordLiftSeed.Seed) :
    (PqxdhRecordLiftWorld.kernel role seed).refined.control.receive_cache.len.val = 0 := by
  have formed := PqxdhRecordLiftWorld.kernel_exact role seed
  cases role with
  | server => exact from_counters_empty _ _ _ _ _ formed
  | beacon => exact from_counters_empty _ _ _ _ _ formed

/-- Every subsequent send-only source prefix preserves the empty cache, so it still refuses every skipped-key read. -/
theorem send_prefix_no_skipped (hmac : HmacSha512) (role : PqxdhRecordLiftInterface.Role)
    (seed : PqxdhRecordLiftSeed.Seed) (current : ConcreteRatchetKernel) (count : Nat)
    (kept : Prefix hmac (PqxdhRecordLiftWorld.kernel role seed) current count) (sequence : U64) :
    RawCtxProtocolReveals.skippedKey current sequence = .None := by
  apply empty_cache_no_skipped current
  exact (congrArg (fun cache : ratchet.control.SequenceCache => cache.len.val) kept.2.2.2.1).trans (seed_empty role seed)

/-- The actually installed honest Build kernel is one of those exact empty-cache source seed kernels. -/
theorem build_no_skipped (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (reached : ((Option PqxdhServerRegistrationPublication.Response × Ledger) × Native n) × Unit)
    (receipt : RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.BuildReceipt sharedTag hmac created reached)
    (sequence : U64) : RawCtxProtocolReveals.skippedKey receipt.hashed.kernel sequence = .None := by
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpenAux.server_kernel sharedTag hmac created reached receipt]
  apply empty_cache_no_skipped
  exact seed_empty _ _

/-- The original actual native getter refuses a skipped-key query whenever its reached selected kernel has an empty receive cache. -/
theorem native_read_none (created : Created) (owned : RegistrationNativeMldsa.Credential control)
    (before : Native n) (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (current : ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner before = some current)
    (empty : current.refined.control.receive_cache.len.val = 0) (sequence : U64) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created owned (.skipped owner sequence) before = none := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read, selected,
    Option.bind_some, empty_cache_no_skipped current empty sequence]

/-- An actual refused skipped-key attempt remains in the complete history but cannot invalidate a previously fresh frozen witness. -/
theorem refused_freshness {budget : PqxdhDeploymentInterface.Budget}
    (witness : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget) (history : History)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (sequence : U64) :
    RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh witness
      (RegistrationNativePlatformPublicAdapterLiveDisclosure.note (.skipped owner sequence) none history) ↔
    RegistrationNativePlatformPublicAdapterLiveFsEvents.Fresh witness history :=
  RegistrationNativePlatformPublicAdapterLiveFsEventControls.rejected_read_fresh witness history (.skipped owner sequence)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.empty_cache_no_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.empty_cache_no_skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.from_counters_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.from_counters_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.seed_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.seed_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.send_prefix_no_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.send_prefix_no_skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.build_no_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.build_no_skipped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.native_read_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.native_read_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.refused_freshness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsSkipped.refused_freshness
