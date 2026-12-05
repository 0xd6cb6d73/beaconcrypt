-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRootMapLift
/-! The root-presence controller projects its current source map, original call observations and complete Word state together. The byte controller uses the already checked original pinned root leaf and preserves the original Fixed observation guard. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Source presence is exactly optional-handle presence and does not inspect interpreted bytes. -/
theorem present_replyBytes (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (optional : Option Handle) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present (replyBytes crypto value optional) =
      optional.isSome := by cases optional <;> rfl

/-- Current source roots, F21t observations and full byte Word state are projected together. -/
noncomputable def projectReference (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (value : PqxdhSecretInputKdf.RootOutput) (before : List (Option Handle) × StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK) :=
  (sourceRoots crypto value before.2.1.1,
    (toObs (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.realize crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot crypto value)) before.1,
      projW crypto value before.2))

/-- The original pinned root leaf supplies the exact byte presence, source-map record and conditional per-call observation. -/
noncomputable def byteRootProgram (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (value : PqxdhSecretInputKdf.RootOutput)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots ×
      (RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs × StateB n source P KemSK)) ProbComp Bool := fun before =>
  let request := RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1
  (fun result => (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present result.1,
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.track (.root request, selected.2) result.1 before.1,
      ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request then before.2.1 ++ [result.1]
        else before.2.1), result.2)))) <$>
    (byteLeaf hmac index value request selected.2).run before.2.2

/-- The complete actual root-presence call preserves its source map, original observations and full byte Word projection. -/
theorem root_program_lift (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (value : PqxdhSecretInputKdf.RootOutput)
    (index : Nat) (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Request)
    (before : List (Option Handle) × StateH n source P KemSK)
    (prior : LiveKnownH hmac before.2.2.1 before.2.1.1) :
    Prod.map id (projectReference crypto value) <$>
      simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto value)
        ((rootProgramH hmac index selected).run before) =
      (byteRootProgram hmac index value selected).run (projectReference crypto value before) := by
  have compared := congrArg (fun work => (fun result =>
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.present result.1,
      (result.2.1,
        ((if RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
          (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) then
            (projectReference crypto value before).2.1 ++ [result.1]
          else (projectReference crypto value before).2.1), result.2.2)))) <$> work)
    (leaf_lift_tracked hmac crypto value index
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1) selected.2 before.2 prior)
  by_cases fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request selected.1)
  · simp only [rootProgramH, StateT.run, bind_pure_comp, simulateQ_map, Functor.map_map,
      projectReference, byteRootProgram, present_replyBytes, toObs, fixed, ite_true,
      List.map_append, List.map_cons, List.map_nil, Prod.map_def, id_eq] at compared ⊢
    convert compared using 1
    congr 1
    funext actual
    cases actual.1 <;> rfl
  · simpa only [rootProgramH, StateT.run, bind_pure_comp, simulateQ_map, Functor.map_map,
      projectReference, byteRootProgram, present_replyBytes, toObs, fixed, ite_true, ite_false,
      List.map_append, List.map_cons, List.map_nil, Prod.map_def, id_eq] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.present_replyBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.present_replyBytes
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectReference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.projectReference
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteRootProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.byteRootProgram
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.root_program_lift
