-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotStateCache
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordCold

/-! Cold Slot state retains the exact original Native, platform, provider, root cache and constructor fields. Existing installed materials are ordinary known slots. Its empty symbolic CTX domain is justified at actual source initialization, rather than assumed from an arbitrary Ready or cold state. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon (Phase)

/-- Existing established kernels become known slots; every inactive owner field is copied verbatim. -/
def knownPhase : Phase RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH → Phase Kernel
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (fromKernel kernel)

/-- Actual cold record data retain all primitive counts, seeds, attempted frames and owner/peer metadata. -/
def knownRecord {n : Nat} (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) : RecordState n :=
  ⟨before.server.map (fun server => ⟨server.sender, RawCtxGenericRoleStorage.mapServer fromKernel server.records⟩),
    before.owners.map knownPhase, before.ownerRaw, before.produced,
    ((fun _ _ => before.primitive.1), Cache.empty), before.seeds, before.used⟩

/-- Cold environment restoration keeps every original passive request and signing receipt. -/
def knownEnvironment {n : Nat}
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvironmentH n) : Environment n :=
  ⟨before.auxiliary, before.requests, (fun _ _ => before.recordRequests), knownRecord before.world, before.signing⟩

/-- Every original root reference, frontend field, parsed count and platform state is copied. -/
def knownNative {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P) : Native n source P :=
  ⟨⟨before.server.control, before.server.pin, before.server.consumed, before.server.sessions,
      knownEnvironment before.server.world⟩,
    before.beacons, before.parsedAccepts, before.roots, before.platform⟩

/-- The Slot client starts from the same original cold Native and literal empty provider/receipt/root tables. -/
def cold {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (before : RegistrationNativeKemServerState.State n source × P) : State n source P KemSK :=
  ((knownNative (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH before),
    ((RegistrationNativeSecretWordKemPool.empty, none), [])), (∅, 0))

/-- Known phase restoration preserves every original owner variant and installed kernel. -/
theorem known_phase_source (key : CtxKey)
    (before : Phase RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) :
    projectPhase key (knownPhase before) = before := by
  cases before <;> simp only [projectPhase, knownPhase, kernel_roundtrip]

/-- The known embedding retains every record field and all original primitive counts. -/
theorem known_record_source {n : Nat} (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.WorldH n) :
    projectRecord key cache (knownRecord before) =
      { before with primitive := (before.primitive.1, ∅) } := by
  have servers : ∀ server : RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH,
      (⟨server.sender, RawCtxGenericRoleStorage.mapServer (projectKernel key)
        (RawCtxGenericRoleStorage.mapServer fromKernel server.records)⟩ :
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.Server
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.KernelH) = server := by
    intro server
    simp only [RawCtxGenericRoleStorage.mapServer, RawCtxGenericRoleStorage.mapPeer, Option.map_map,
      Function.comp_def, kernel_roundtrip]
    congr 3
    funext kid
    cases found : server.records.server.peers kid with
    | none => rfl
    | some peer => cases peer; rfl
  simp only [projectRecord, knownRecord, Cache.restrict_empty, Option.map_map, List.map_map,
    Function.comp_def, servers, known_phase_source]
  simp

/-- The local empty-cache fact restores the complete original Native, without changing another coordinate. -/
theorem known_native_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P)
    (empty : before.server.world.world.primitive.2 = ∅) : projectNative key cache (knownNative before) = before := by
  have world := known_record_source key cache before.server.world.world
  rw [← empty] at world
  simp only [projectNative, knownNative, projectEnvironment, knownEnvironment, world]

/-- Every cold current/historical cache cut is internally empty, independent of the future selected key. -/
theorem cold_state_caches {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RegistrationNativeKemServerState.State n source × P) :
    StateCaches key cache (cold (KemSK := KemSK) before) := by
  constructor
  · exact Cache.empty_present key cache
  · intro entry member
    simp only [cold, List.not_mem_nil] at member

/-- Actual empty initialization restores the exact complete original handle cold state. -/
theorem cold_source {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (key : CtxKey) (cache : CtxRO.QueryCache)
    (before : RegistrationNativeKemServerState.State n source × P)
    (empty : (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH before).server.world.world.primitive.2 = ∅) :
    projectState key cache (cold (KemSK := KemSK) before) =
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold before := by
  simp only [projectState, projectWord, cold, known_native_source key cache _ empty,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.cold, List.map_nil]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownPhase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownEnvironment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownEnvironment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.knownNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_phase_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_phase_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_record_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_record_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_state_caches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_state_caches

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.known_native_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold_state_caches includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Cache.empty_present]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.cold excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.source,
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.CtxRomAuth.ctxRandomOracle]
