-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization
import BeaconcryptCore.Computational.RegistrationNativeG3MaterializedProtocol
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterializedTables
import BeaconcryptCore.Computational.RegistrationNativePlatformMaterializedFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformSelectiveEntropyExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicWorldObservation
/-! The actual adaptive callback-block logger reaches the original known-materialized World source. Its private translation equality is proved from the actual current callback bodies and demand observer; no caller source correspondence is assumed. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeG3AuditedWorld (Seeds)
open RegistrationNativeG3MaterializedLocal (handler translate)
open RegistrationNativeG3LocalKeys (State project)
open RegistrationNativeG3LocalMaterialCompletedSource (cache)
open RegistrationNativeG3LocalMaterialCompletion (put)
variable {n : Nat} {I KemSK ProviderState Reader Response A : Type} {base : OracleSpec I}
variable (table : PqxdhRecordLiftInterface.Slot n → PqxdhDeploymentHiddenLayout.Material)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)

private theorem projected (full : Bool) (seeds : Seeds n)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) A) (before : State n KemSK ProviderState) :
    (simulateQ (handler full table seeds setup codec route wire sign seed scalar candidate provider) work).run' before =
      (simulateQ (handler full table seeds setup codec route wire sign seed scalar candidate provider) work).run' (project before) := by
  have same := congrArg (Functor.map Prod.fst)
    (RegistrationNativeG3MaterializedLocalKeys.fixed_program_project table setup codec route wire sign seed scalar candidate provider
      (simulateQ (translate full seeds) work) before)
  simpa only [handler, QueryImpl.simulateQ_compose, StateT.run'_eq, Functor.map_map, Prod.map_def, id_eq] using same

private theorem source_of_translation (seeds : Seeds n)
    (work : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) A)
    (same : simulateQ (translate true seeds) work = simulateQ (translate false seeds) work)
    (before : State n KemSK ProviderState) :
    (simulateQ (handler true table seeds setup codec route wire sign seed scalar candidate provider) work).run' before =
      Prod.fst <$> RegistrationNativeG3GuardedCoupling.known setup codec route seeds
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider)
          work).run (put before (cache table)).1) before.2 := by
  have literal : (simulateQ (handler true table seeds setup codec route wire sign seed scalar candidate provider) work).run' (project before) =
      (simulateQ (handler false table seeds setup codec route wire sign seed scalar candidate provider) work).run' (project before) := by
    simp only [handler, QueryImpl.simulateQ_compose, same]
  have mixed := (projected table setup codec route wire sign seed scalar candidate provider true seeds work before).trans literal
  have actual := congrArg (Functor.map Prod.fst)
    (RegistrationNativeG3LocalMaterialCompletedSource.world_source table setup codec route wire sign seed scalar candidate provider
      (simulateQ (translate false seeds) work) before)
  have pulled := congrArg (fun program =>
    (fun result => result.1.1) <$> (simulateQ (CborRecordWorldSimulation.guarded setup codec route) program).run before.2)
    (RegistrationNativeG3MaterializedSelectivePullback.program_source setup wire sign seed scalar candidate provider seeds work
      (put before (cache table)).1)
  simp only [handler, QueryImpl.simulateQ_compose, StateT.run'_eq] at mixed
  simp only [Functor.map_map, Prod.map_def, id_eq] at actual
  have sameRealize : RegistrationNativeG3GuardedMaterializedWorld.realize seeds = RegistrationNativeG3MaterializedWorld.realize seeds := rfl
  have joined := mixed.trans (actual.symm.trans pulled.symm)
  simpa only [StateT.run'_eq, RegistrationNativeG3GuardedCoupling.known,
    RegistrationNativeG3GuardedMaterializedWorld.source, handler, sameRealize, QueryImpl.simulateQ_compose,
    Functor.map_map, Prod.map_def, id_eq, Function.comp_def] using joined
variable {Platform E : Type}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (checks : PqxdhServerAuthExperiment.Checks) (source : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (NativeBlock)
local notation "blocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
  setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The actual callback-block program has the original known-World source, with its materialization identity derived internally from the current callbacks. Only the original private accounting/cache state is projected; actual tags and demand positions remain in the result. -/
theorem program_source (seeds : Seeds n) (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
    (before : State n KemSK ProviderState) :
    (simulateQ (handler true table seeds setup codec route wire sign seed scalar candidate provider)
      ((simulateQ blocks work).run front)).run' before =
      Prod.fst <$> RegistrationNativeG3GuardedCoupling.known setup codec route seeds
        ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate provider)
          ((simulateQ blocks work).run front)).run (put before (cache table)).1) before.2 := by
  exact source_of_translation table setup codec route wire sign seed scalar candidate provider seeds
    ((simulateQ blocks work).run front)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockMaterialization.program_translation
      setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      seeds work front) before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownSource.program_source
