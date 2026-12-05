-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietLeaves
/-! The actual shared World effects use pure state updates or source ProbComp coins. Hidden legacy kernels, hash cache access and administrative installation therefore cannot issue protected cell disclosures, including on failed paths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhRecordLiftInterface
variable {n : Nat}

/-- Counted World sampling forwards its complete source ProbComp through ordinary coins. -/
theorem sampled_quiet {A : Type} (work : ProbComp A) (state : WorldH n) :
    ((sampledH work).run state).AllQueriesSatisfy NonReveal :=
  allQueriesSatisfy_bind (coins_quiet _) (fun _ => allQueriesSatisfy_pure _ _)

/-- Legacy resolution is pure for known kernels and source sampling for hidden kernels. -/
theorem resolve_quiet (role : Role) (reference : KernelRef n) (state : WorldH n) :
    ((resolveH role reference).run state).AllQueriesSatisfy NonReveal := by
  cases reference with
  | known current => exact allQueriesSatisfy_pure _ _
  | hidden slot =>
    exact allQueriesSatisfy_bind (sampled_quiet _ state) (fun _ => allQueriesSatisfy_pure _ _)

/-- Server installation retains every real vacancy check and quiet legacy resolution. -/
theorem server_install_quiet (keyId : U64) (binding : PeerBinding) (reference : KernelRef n)
    (state : WorldH n) : ((installServerRefH keyId binding reference).run state).AllQueriesSatisfy NonReveal := by
  simp only [installServerRefH, StateT.run]
  split
  · simp
  · split
    · exact allQueriesSatisfy_bind (resolve_quiet _ _ state) (fun _ => allQueriesSatisfy_pure _ _)
    · simp

/-- Beacon installation retains every real phase/use check and quiet legacy resolution. -/
theorem beacon_install_quiet (owner : Nat) (shell : BeaconShell) (reference : KernelRef n)
    (state : WorldH n) : ((installBeaconRefH owner shell reference).run state).AllQueriesSatisfy NonReveal := by
  simp only [installBeaconRefH, StateT.run]
  split
  · exact allQueriesSatisfy_bind (resolve_quiet _ _ state) (fun _ => allQueriesSatisfy_pure _ _)
  · simp

/-- Every actual World capability is quiet, including hash and hidden-kernel installation. -/
theorem capability_quiet (query : (CapabilitySpec n).Domain) (state : WorldH n) :
    ((capabilityH query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | peerPresent keyId => exact allQueriesSatisfy_pure _ _
  | ownerPresent owner => exact allQueriesSatisfy_pure _ _
  | appendOwner init sent phase => exact allQueriesSatisfy_pure _ _
  | advanceOwner owner phase =>
    simp only [capabilityH, StateT.run]
    split
    · split <;> simp
    · simp
  | installServer keyId binding reference => exact server_install_quiet keyId binding reference state
  | installBeacon owner shell reference => exact beacon_install_quiet owner shell reference state
  | hash bytes =>
    exact allQueriesSatisfy_bind (sampled_quiet _ state) (fun _ => allQueriesSatisfy_pure _ _)

/-- Exact accounting before a World query does not add a disclosure effect. -/
theorem effects_quiet (query : (EnvEffects n).Domain) (state : WorldH n) :
    ((effectsH query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl coin => exact sampled_quiet _ _
  | inr request => exact capability_quiet _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sampled_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.sampled_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.resolve_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.resolve_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_install_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.beacon_install_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.capability_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.capability_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.effects_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.effects_quiet
