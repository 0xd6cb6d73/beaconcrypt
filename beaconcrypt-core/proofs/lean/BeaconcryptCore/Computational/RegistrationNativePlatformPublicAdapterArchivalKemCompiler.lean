-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryKemHandler
import BeaconcryptCore.Computational.RegistrationNativeStateInterpreter
/-! The current low source callbacks compile to the existing indexed true-cost KEM client, preserving full classical archive coordinates and keeping private KEM keys in the separate service state. This operational compiler does not yet assert the KEM or secret-input secrecy hop. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler
private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem interpret_packed {I KemSK P ClientState Value : Type} {base : OracleSpec I}
    {setup : PqxdhServerAuthExperiment.Setup base KemSK}
    (work : StateT ClientState (RegistrationNativePlatformKemCountedProgram.M KemSK P) Value) :
    RegistrationNativeStateInterpreter.interpret (RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem)
      (RegistrationNativePlatformPackedState.pack work) = RegistrationNativePlatformKemCountedProgram.execute setup work := by
  funext before
  simp only [RegistrationNativeStateInterpreter.interpret, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformInterpret.state, RegistrationNativePlatformKemCountedProgram.execute,
    RegistrationNativePlatformKemCountedProgram.runState, RegistrationNativeKemCountedProgram.evaluate,
    StateT.run, simulateQ_map, map_apply, Functor.map_map, Prod.map, id_eq]
  rfl

open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)


open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
abbrev Spec := RegistrationNativePlatformPublicAdapterLowSpec.Spec
abbrev Client (n : Nat) (source : RegistrationNativeMldsa.Source) := RegistrationNativeKemServerState.State n source


noncomputable def typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (Client n source) (RegistrationNativePlatformKemCountedProgram.M KemSK P)) :=
  RegistrationNativePlatformOrdinaryKemHandler.handler setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)

noncomputable def free : QueryImpl Spec
    (StateT (Client n source × P) (OracleComp (RegistrationNativeKemCountedProgram.Spec KemSK))) := fun selected =>
  RegistrationNativePlatformPackedState.pack (simulateQ (typed configuration created credential)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter selected)))

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every current low callback has its exact indexed KEM implementation, retaining all native/client/platform fields and the separate actual private pool. -/
theorem query (selected : Spec.Domain)
    (before : RegistrationNativeExperiment.State n KemSK source × P) :
    (RegistrationNativeStateInterpreter.interpret
      (RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem)
      (free configuration created credential selected)).run
        (RegistrationNativePlatformKemCountedBundle.project before) =
      Prod.map id RegistrationNativePlatformKemCountedBundle.project <$>
        (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential selected).run before := by
  have callbacks := RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional
  have actual : RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel (n := n) configuration created credential selected =
      RegistrationNativePlatformPackedState.pack
        (simulateQ (RegistrationNativePlatformOrdinaryExperiment.handler setup checks RegistrationNativeConcreteCodec.wire
          RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created source credential
          configuration.keyView configuration.sealFailure
          (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets))
          (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter selected))) := by
    unfold RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel
    rw [QueryImpl.apply_compose, ← RegistrationNativePlatformPackedState.simulate_pack]
    unfold RegistrationNativePlatformPublicAdapterDispatcherCore.native
      RegistrationNativePlatformPublicAdapterRawModel.raw RegistrationNativePlatformPublicAdapterRawModel.typed
    rw [QueryImpl.simulateQ_compose, callbacks]
  rw [actual, free, interpret_packed]
  exact RegistrationNativePlatformOrdinaryKemHandler.program_source setup checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation created credential
    configuration.keyView configuration.sealFailure
    (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) _ before.1 before.2

abbrev State := (Client n source × P) × Archive

def project (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
    (n := n) (KemSK := KemSK) (P := P) (source := source)) :
    State (n := n) (P := P) (source := source) × PqxdhLiveKemBirth.Pool KemSK :=
  (((RegistrationNativeKemServerState.ofNative before.1.1, before.1.2), before.2), before.1.1.pool)

noncomputable def advance (before after : Client n source) (past : Archive) : Archive :=
  past ++ RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++
    (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created after ++
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral after)

noncomputable def annotated : QueryImpl Spec
    (StateT (State (n := n) (P := P) (source := source))
      (OracleComp (RegistrationNativeKemCountedProgram.Spec KemSK))) := fun selected before =>
  (fun result => (result.1,
    (result.2, advance created before.1.1 result.2.1 before.2))) <$>
      (free configuration created credential selected).run before.1

noncomputable def interpreted : QueryImpl Spec
    (StateT (State (n := n) (P := P) (source := source) × PqxdhLiveKemBirth.Pool KemSK) ProbComp) :=
  fun selected => RegistrationNativeStateInterpreter.interpret
    (RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem)
    (annotated configuration created credential selected)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual boundary-by-boundary archival accumulation commutes with the existing indexed KEM compiler; the private pool is never an archive capability. -/
theorem annotated_query (selected : Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
      (n := n) (KemSK := KemSK) (P := P) (source := source)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential selected).run before =
      (interpreted configuration created credential selected).run (project before) := by
  let finish (result : Spec.Range selected × ((Client n source × P) × PqxdhLiveKemBirth.Pool KemSK)) :=
    (result.1, ((result.2.1,
      advance created (RegistrationNativeKemServerState.ofNative before.1.1) result.2.1.1 before.2), result.2.2))
  have same := congrArg (Functor.map finish) (query configuration created credential selected before.1)
  simpa only [RegistrationNativePlatformPublicAdapterArchivalCore.interpreter,
    RegistrationNativePlatformPublicAdapterArchivalCore.advance, interpreted, annotated,
    RegistrationNativeStateInterpreter.interpret, RegistrationNativePlatformPackedState.pack,
    RegistrationNativePlatformInterpret.state, StateT.run, simulateQ_map, map_apply,
    Functor.map_map, project, RegistrationNativePlatformKemCountedBundle.project,
    advance, RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral_native, finish, Prod.map, id_eq] using same.symm

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The entire adaptive current-source first phase has its own indexed KEM client and exact classical archive, with no whole-runtime correspondence premise. -/
theorem program {Value : Type} (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalCore.State
      (n := n) (KemSK := KemSK) (P := P) (source := source)) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalCore.interpreter configuration created credential) work).run before =
      (RegistrationNativeStateInterpreter.interpret
        (RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem)
        (simulateQ (annotated configuration created credential) work)).run (project before) := by
  rw [RegistrationNativeStateInterpreter.simulate_interpret]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (annotated_query configuration created credential) work before

def restore (before : State (n := n) (P := P) (source := source) × PqxdhLiveKemBirth.Pool KemSK) :
    RegistrationNativePlatformPublicAdapterArchivalCore.State
      (n := n) (KemSK := KemSK) (P := P) (source := source) :=
  ((RegistrationNativeKemServerState.toNative before.1.1.1 before.2, before.1.1.2), before.1.2)

noncomputable def complete {Value : Type} (before : Client n source)
    (result : Value × (State (n := n) (P := P) (source := source) × PqxdhLiveKemBirth.Pool KemSK)) : Archive :=
  RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created before ++ result.2.1.2 ++
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created result.2.1.1.1

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers in
/-- The public normalized reveal is calculated by the executable KEM client without reading any KEM key. -/
theorem complete_project {Value : Type}
    (before : RegistrationNativeExperiment.State n KemSK source)
    (result : Value × RegistrationNativePlatformPublicAdapterArchivalCore.State
      (n := n) (KemSK := KemSK) (P := P) (source := source)) :
    complete created (RegistrationNativeKemServerState.ofNative before) (Prod.map id project result) =
      RegistrationNativePlatformPublicAdapterArchivalCore.complete created before result := by
  simp only [complete, project, Prod.map, id_eq,
    RegistrationNativePlatformPublicAdapterArchivalCore.complete,
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields_native]

/-- The actual current source first reply, terminal backend/platform and normalized reveal are the exact same observation of its derived indexed KEM client. -/
theorem source_post_view {Value : Type} (work : OracleComp Spec Value)
    (before : RegistrationNativePlatformExtractedSdkPublic.State
      (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential))
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (fun result => ((Prod.fst <$> result.1, (result.2.1, result.2.2.1)),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (RegistrationNativePlatformPublicAdapterArchivalCapture.complete configuration.view
          (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
            (RegistrationNativePlatformPublicAdapterAuditLowModel.physical configuration created credential before.1 before.2)) result))) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
        (RegistrationNativePlatformPublicAdapterArchivalNormal.initial configuration created credential before log) =
      (fun result => (((.ok result.1 : RustM Value),
        RegistrationNativePlatformPublicAdapterArchivalCore.backend (restore result.2)),
        RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
          (complete created (RegistrationNativeKemServerState.ofNative before.1.1.1) result))) <$>
        (RegistrationNativeStateInterpreter.interpret
          (RegistrationNativeKemCountedProgram.handler setup.baseImpl setup.kem)
          (simulateQ (annotated configuration created credential) work)).run
            (project (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log)) := by
  have first := RegistrationNativePlatformPublicAdapterArchivalCore.source_post_view
    configuration created credential work before log
  have second := congrArg (fun computation =>
    (fun result => (((.ok result.1 : RustM Value),
      RegistrationNativePlatformPublicAdapterArchivalCore.backend (restore result.2)),
      RegistrationNativePlatformPublicAdapterArchivalCapture.disclose
        (complete created (RegistrationNativeKemServerState.ofNative before.1.1.1) result))) <$> computation)
    (program configuration created credential work
      (before.1.1, RegistrationNativePlatformPublicAdapterArchivalCapture.capture configuration.view log))
  simp only [Functor.map_map, complete_project] at second
  exact first.trans second

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.annotated_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.annotated_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.complete_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.complete_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.source_post_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemCompiler.source_post_view
