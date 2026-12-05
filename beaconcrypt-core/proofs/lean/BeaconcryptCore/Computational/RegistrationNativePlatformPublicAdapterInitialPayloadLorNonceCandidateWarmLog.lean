-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks
/-! The concrete warm source dictionary retains its complete private event log through each actual callback and every adaptive continuation. Its current source includes the owned transcript AD-hash operation; both sides retain full states, actual failures and the same demand/seal events. This exact source transport adds no query or caller execution law and does not yet establish typed callback provenance or atom credit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog
open CtxRomAuth AdaptiveCtxReceive
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks (trackerEvent)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (logged)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource (Full Target embed compiled actual)
variable {n : Nat} {I KemSK ProviderState Reader Response : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material) (key : CtxKey)

noncomputable def loggedCompiled := logged trackerEvent (compiled setup codec route wire sign seed scalar candidate provider materials key)

noncomputable def loggedActual := logged trackerEvent (actual (n := n) setup codec route wire sign seed scalar candidate provider key)

def project (before : Full n KemSK ProviderState × List (Event n)) : Target n KemSK ProviderState × List (Event n) :=
  (embed materials before.1, before.2)

theorem query_source (query : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain)
    (before : Full n KemSK ProviderState) (log : List (Event n)) :
    Prod.map id (project materials) <$>
      (loggedCompiled setup codec route wire sign seed scalar candidate provider materials key query).run (before, log) =
      (loggedActual setup codec route wire sign seed scalar candidate provider key query).run (embed materials before, log) := by
  simpa only [loggedCompiled, loggedActual, logged, StateT.run, Functor.map_map, project, Prod.map, id_eq] using
    congrArg (Functor.map (fun (result : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Range query × Target n KemSK ProviderState) =>
      (result.1, (result.2, log ++ (trackerEvent query result.1).toList))))
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmTrackedSource.query_source setup codec route wire sign seed scalar candidate provider materials key query before)

theorem program_source {A : Type}
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) A)
    (before : Full n KemSK ProviderState) (log : List (Event n)) :
    Prod.map id (project materials) <$>
      (simulateQ (loggedCompiled setup codec route wire sign seed scalar candidate provider materials key) work).run (before, log) =
      (simulateQ (loggedActual setup codec route wire sign seed scalar candidate provider key) work).run (embed materials before, log) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ (project materials)
    (fun query current => query_source setup codec route wire sign seed scalar candidate provider materials key query current.1 current.2)
    work (before, log)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.loggedCompiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.loggedCompiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.loggedActual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.loggedActual

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmLog.program_source
