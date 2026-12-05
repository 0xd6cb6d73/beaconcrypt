-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting
/-! Whole selected World publication commutes with native material interpretation. All peer maps, Beacon owner positions, raw-attempt counters and attempted-frame tags are retained. These are literal state and source-controller equations with no secrecy or successful-run premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedSealJournal (Frames)
variable {n : Nat} {P E : Type}

/-- Every actual attempted frame retains its original handle tag and chronological position under native interpretation. -/
theorem produce (key : RootOutput) (tag : PqxdhDeploymentInterface.FrameTag) (frames : Frames) (before : State n) :
    native key (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.produce tag frames before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.produce tag frames (native key before) := rfl

/-- Complete Server record-state replacement retains its actual sender and every unrelated World field. -/
theorem server (key : RootOutput) (before : State n) (current : Server) (records : Records) :
    native key { before with server := some { current with records := records } } =
      { native key before with server := some { nativeServer key current with
        records := RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedMessageReveals.nativeKernel key) records } } := rfl

/-- Complete Beacon record-state replacement retains the actual owner index, full shell/kernel, raw counter and all unrelated World fields. -/
theorem beacon (key : RootOutput) (before : State n) (owner : Nat) (phase : Phase) (attempts : Nat) :
    native key { before with owners := before.owners.set owner phase, ownerRaw := Function.update before.ownerRaw owner attempts } =
      { native key before with owners := (native key before).owners.set owner (nativePhase key phase), ownerRaw := Function.update (native key before).ownerRaw owner attempts } := by
  simp only [native, List.map_set]

/-- The executable selected World phase controller is the literal generic Beacon source routing with the same original owner operation and stored metadata. -/
theorem phase (source : FixedHkdfSha512NoSaltSource)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.phaseStep source reserve prior parent target nonce next read query =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedOwnerJournal.operation source reserve prior parent target nonce next) read query := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.produce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.produce

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPublication.phase
