-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietNative
/-! The actual first-record preparation never discloses an initial half. It performs one known/step derivation or rejects a malformed root constructor, while all role markers and reference lookups remain pure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Actual birth accepts only its existing initial-chain shape and never reveals either half. -/
theorem birth_quiet (crypto : FixedHkdfSha512NoSaltSource) (beacon : Bool) (seedHandle : Handle) :
    (prepareBirthH crypto beacon seedHandle).AllQueriesSatisfy NonReveal := by
  unfold prepareBirthH
  split
  · exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_bind (chain_quiet _) (fun _ => allQueriesSatisfy_pure _ _)

/-- Recording the original KDF kind and charge is a pure native update. -/
theorem record_kind_quiet (kind : RegistrationWorldAgreement.RecordCall) (charge : Bool)
    (state : StateH n source P KemSK) :
    ((recordKindH kind charge).run state).AllQueriesSatisfy NonReveal := by
  apply native_quiet
  intro _
  exact allQueriesSatisfy_pure _ _

/-- Looking up the actual root reference issues no cell query or rendering request. -/
theorem reference_quiet (reference : RegistrationNativeSecretWord.Key) (state : StateH n source P KemSK) :
    ((referenceHandleH reference).run state).AllQueriesSatisfy NonReveal := allQueriesSatisfy_pure _ _

/-- The complete first Server schedule keeps both marker order and all failure branches. -/
theorem server_schedule_quiet (crypto : FixedHkdfSha512NoSaltSource)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.Spec KernelH).Domain)
    (state : StateH n source P KemSK) :
    ((serverScheduleH crypto query).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact record_kind_quiet _ _
  · intro _
    apply state_bind_quiet
    · exact record_kind_quiet _ _
    · intro _
      apply state_bind_quiet
      · exact reference_quiet _
      · intro seedHandle
        apply state_bind_quiet
        · exact state_lift_quiet _ (birth_quiet crypto false seedHandle)
        · intro born _
          cases born <;> exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.birth_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.birth_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_kind_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.record_kind_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.reference_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.reference_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_schedule_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.server_schedule_quiet
