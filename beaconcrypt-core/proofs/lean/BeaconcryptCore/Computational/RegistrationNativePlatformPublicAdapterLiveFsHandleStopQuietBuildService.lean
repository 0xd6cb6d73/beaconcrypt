-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBuildPrimitives
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBuildPublish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietRecordSuffix
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietPublicationSuffix
/-! The actual Build service composes its original schedule, first-record, publication and typed-installation suffix. Every local structural callback certificate is discharged by its concrete source implementation here; no source invariant or caller whole-method certificate is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
/-- Private installation keeps the exact pure begin result and actual typed vacancy update. -/
theorem private_install_quiet {Encoded : Type} (control : pqxdh.ServerState)
    (published : RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published KernelH Encoded)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program installKernelH control published).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program
  split <;> exact allQueriesSatisfy_pure _ _

/-- Failed/refused publication never installs; successful publication uses the exact typed callback. -/
theorem private_after_quiet {Encoded : Type} (control : pqxdh.ServerState)
    (result : RustM (core.result.Result
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.Published KernelH Encoded) pqxdh.ServerState))
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after installKernelH control result).run state).AllQueriesSatisfy NonReveal := by
  cases result with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok outcome => cases outcome with
    | Err previous => exact allQueriesSatisfy_pure _ _
    | Ok published => exact private_install_quiet control published state

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- The original private first-record carrier only maps an already certified exact source suffix. -/
theorem private_record_quiet
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program
      (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation) (recordHashH cfg.setup codec cfg.erased)
      (writeRecordH cfg.helper) pending).run state).AllQueriesSatisfy NonReveal := by
  apply state_map_quiet
  exact record_suffix_quiet (writeRecordH cfg.helper) (write_record_quiet cfg.helper)
    (recordHashH cfg.setup codec cfg.erased) (record_hash_quiet cfg.setup codec cfg.erased)
    (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation)
    (sealing_quiet cfg.setup codec cfg.view cfg.failure cfg.allocation) _

/-- Publication retains its original private kernel while every sign/encoder callback is concrete. -/
theorem private_publication_quiet
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response KernelH)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program
      (signingH cfg.credential) (encodeResponseH cfg.writer) pending).run state).AllQueriesSatisfy NonReveal := by
  apply state_map_quiet
  exact publication_program_quiet (encodeResponseH cfg.writer) (encode_quiet cfg.writer)
    (signingH cfg.credential) (signing_quiet cfg.credential) _

/-- Every actual record result enters the original publication continuation with its reached state. -/
theorem private_from_aead_publication_quiet
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead
      (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation) (recordHashH cfg.setup codec cfg.erased)
      (writeRecordH cfg.helper) (signingH cfg.credential) (encodeResponseH cfg.writer) pending).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact private_record_quiet cfg codec pending
  · intro result before
    unfold RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.continueResult
    cases result with
    | fail error => exact allQueriesSatisfy_pure _ _
    | div => exact allQueriesSatisfy_pure _ _
    | ok outcome => cases outcome with
      | Err previous => exact allQueriesSatisfy_pure _ _
      | Ok published => exact private_publication_quiet cfg published before

/-- The full exact private first-record completion discharges all concrete callback certificates. -/
theorem private_from_aead_quiet (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
      (sealingH cfg.setup codec cfg.view cfg.failure cfg.allocation) (recordHashH cfg.setup codec cfg.erased)
      (writeRecordH cfg.helper) (signingH cfg.credential) (encodeResponseH cfg.writer) installKernelH control pending).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact private_from_aead_publication_quiet cfg codec pending
  · intro result before
    exact private_after_quiet control result before

/-- The actual full Build service keeps schedule-before-completion order for every result. -/
theorem build_service_quiet (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (state : StateH n source P KemSK) :
    ((buildServiceH cfg.setup codec cfg.credential cfg.view cfg.failure cfg.allocation cfg.erased cfg.helper cfg.writer
      control reference initial).run state).AllQueriesSatisfy NonReveal := by
  apply state_bind_quiet
  · exact server_schedule_quiet cfg.setup.source _
  · intro result before
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.continueResult
    cases result with
    | fail error => exact allQueriesSatisfy_pure _ _
    | div => exact allQueriesSatisfy_pure _ _
    | ok outcome => cases outcome with
      | Err previous => exact allQueriesSatisfy_pure _ _
      | Ok pending => exact private_from_aead_quiet cfg codec control pending before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_install_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_install_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_after_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_after_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_publication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_publication_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_from_aead_publication_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_from_aead_publication_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_from_aead_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.private_from_aead_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.build_service_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.build_service_quiet
