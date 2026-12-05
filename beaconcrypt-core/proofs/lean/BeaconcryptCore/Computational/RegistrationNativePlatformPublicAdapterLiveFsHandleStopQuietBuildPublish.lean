-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBranches
/-! Actual record writing, signing, encoding and installation retain every configured platform and World effect. Their source ASTs are interpreted through their genuine callbacks, and cannot issue a root/lineage disclosure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
attribute [local irreducible] AdapterRecordHelperRouting.route AdapterRegistrationWriterRequestExtraction.encodeResponse

/-- The actual extracted writer and post-reply source marker are both quiet. -/
theorem write_record_quiet (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (state : StateH n source P KemSK) :
    ((writeRecordH helper request).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · intro before
    unfold RegistrationNativePlatformSourceCompletion.writeWith
    apply state_map_quiet
    intro current
    exact quiet_simulate_run _ (fun _ => True) (fun query _ => platform_quiet (helper query))
      _ (all_queries _) current
  · intro reply
    apply state_bind_quiet
    · exact record_kind_quiet _ _
    · intro _ _
      exact allQueriesSatisfy_pure _ _

/-- Shared signing preserves its real hash, source sampler and appended signing receipt. -/
theorem signing_quiet (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (state : StateH n source P KemSK) :
    ((signingH credential query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | hash request => exact world_quiet _ (effects_quiet (.inr (.hash (RegistrationInputs.hashBytes request)))) state
  | sign request payload digest =>
    apply state_bind_quiet
    · intro before
      exact world_quiet _ (sampled_quiet _) before
    · intro reply
      apply state_bind_quiet
      · intro before
        apply native_quiet
        intro _
        exact allQueriesSatisfy_pure _ _
      · intro _ _
        exact allQueriesSatisfy_pure _ _

/-- Every dynamic encoding path uses only configured writer ProbComp callbacks. -/
theorem encode_quiet (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (state : StateH n source P KemSK) :
    ((encodeResponseH writer view).run state).AllQueriesSatisfy NonReveal :=
  quiet_simulate_run _ (fun _ => True) (fun query _ => platform_quiet (writer query))
    _ (all_queries _) state

/-- Typed kernel installation is its exact pure vacancy/accounting update. -/
theorem install_kernel_quiet (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (state : StateH n source P KemSK) :
    ((installKernelH keyId binding kernel).run state).AllQueriesSatisfy NonReveal := by
  apply world_quiet
  intro _
  exact allQueriesSatisfy_pure _ _

/-- Owned AD hashing uses the actual shared World cache and pure response conversion. -/
theorem ad_hash_quiet (request : registration.HashRequest) (state : StateH n source P KemSK) :
    ((adHashH request).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · intro before
    exact world_quiet _ (effects_quiet _) before
  · intro _ _
    exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.write_record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.write_record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.signing_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.signing_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.encode_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.encode_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.install_kernel_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.install_kernel_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ad_hash_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ad_hash_quiet
