-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRootProgramLift
/-! Actual root-reference completions reconstruct the literal source root resumption while preserving its source map, Fixed observations and complete byte Word state. Server, Beacon and refused effects retain every original field. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem interpreted_resume (pending : agreement.RootKdfPending) (word : Word)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (reply : core.option.Option (Array U8 32#usize)) :
    RustM.ok (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track
        (.root (RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending), word) reply roots)
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present reply))) = pending.resume reply := by
  cases reply with
  | none => exact (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none pending word roots).symm
  | some root => exact (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some pending word root roots).symm

/-- The original pinned root leaf feeds the literal source resumption and retains its exact reached private state. -/
noncomputable def byteRootCompletion (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (value : PqxdhSecretInputKdf.RootOutput) (pending : agreement.RootKdfPending) (word : Word) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) ProbComp
      (RustM agreement.AgreementEffect) := fun before =>
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request pending
  (fun result => (pending.resume result.1,
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track (.root request, word) result.1 before.1,
      ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.2.1 ++ [result.1]
        else before.2.1), result.2)))) <$>
    (byteLeaf hmac index value request word).run before.2.2

/-- Interpreting the actual reference completion is exactly original source resumption with the full reached map, observations and Word state. -/
theorem completion_program_lift (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (pending : agreement.RootKdfPending) (word : Word)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : LiveKnownH hmac before.2.2.1 before.2.1.1) :
    (fun result => (RustM.ok (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret
      (sourceRoots crypto value result.2.2.1.1) result.1), projectReference crypto value result.2)) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((simulateQ (rootProgramH hmac index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program pending word)).run before) =
      (byteRootCompletion hmac index value pending word).run (projectReference crypto value before) := by
  have compared := congrArg (fun work => (fun result =>
    (RustM.ok (RegistrationNativePlatformPublicAdapterArchivalRootReference.interpret result.2.1
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.resume pending word result.1)), result.2)) <$> work)
    (root_program_lift hmac crypto value index (pending, word) before prior)
  simpa only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.program,
    simulateQ_map, simulateQ_spec_query, map_apply, Functor.map_map, Prod.map_def, id_eq,
    byteRootProgram, byteRootCompletion, StateT.run, interpreted_resume, projectReference] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteRootCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteRootCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.completion_program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.completion_program_lift
