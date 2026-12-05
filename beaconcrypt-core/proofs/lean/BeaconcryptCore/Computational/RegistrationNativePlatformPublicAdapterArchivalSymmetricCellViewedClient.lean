-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedAmbient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient
/-! The complete actual source compiler retains literal operation-kind provenance for first-miss selection. All views erase to ONE full76 address cache; the original platform effects, native state, source counters and callback continuations remain joint. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Ambient)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient (Other ExternalSpec External other)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion (ViewedRO)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

abbrev Spec (E : Type) := Other E + ViewedRO

def coins : QueryImpl unifSpec (OracleComp (Spec E)) := fun query => (Spec E).query (.inl (.inl query))
def cells : QueryImpl ViewedRO (OracleComp (Spec E)) := fun query => (Spec E).query (.inr query)
def external (query : (ExternalSpec E).Domain) : OracleComp (Spec E) ((ExternalSpec E).Range query) :=
  (Spec E).query (.inl (.inr query))

def forget : QueryImpl (Spec E) (OracleComp (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.Spec E))
  | .inl query => (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.Spec E).query (.inl query)
  | .inr request => (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.Spec E).query (.inr request.address)

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error) (erased : commitment.CommitmentTranscript)

noncomputable def compile : QueryImpl (Ambient n source E)
    (StateT (RegistrationNativeKemServerState.State n source) (OracleComp (Spec E))) :=
  RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedAmbient.ambientService coins cells setup checks wire route
    representation created credential view failure (fun before capacity => external (.allocate before capacity))
    (external .reserveRegistration) (external .reservePeer) (fun capacity => external (.reserveFrame capacity)) erased
    (fun query => external (.helper query)) (fun query => external (.writer query))

/-- Forgetting only source operation-kind tags recovers the ENTIRE existing free native/platform compiler, including actual Current.build and both ongoing directions. -/
theorem query_forget (query : (Ambient n source E).Domain) (before : RegistrationNativeKemServerState.State n source) :
    simulateQ forget ((compile setup checks wire route representation created credential view failure erased query).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.compile setup checks wire route representation
        created credential view failure erased query).run before := by
  have law := RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedAmbient.ambient_interpret forget coins cells
    setup checks wire route representation created credential view failure
    (fun before capacity => external (.allocate before capacity)) (external .reserveRegistration) (external .reservePeer)
    (fun capacity => external (.reserveFrame capacity)) erased (fun query => external (.helper query)) (fun query => external (.writer query)) query
  have normalized := congrFun law before
  simp only [coins, cells, external, forget, simulateQ_spec_query, RegistrationNativePlatformInterpret.state] at normalized
  convert normalized using 1 <;> rfl

/-- Every adaptive complete callback tree preserves the same full native/platform free execution after erasing only its public operation-kind tags. -/
theorem program_forget (work : OracleComp (Ambient n source E) Value) (before : RegistrationNativeKemServerState.State n source) :
    simulateQ forget ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.compile setup checks wire route representation
        created credential view failure erased) work).run before :=
  simulateQ_StateT_compose (compile setup checks wire route representation created credential view failure erased) forget
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.compile setup checks wire route representation created credential view failure erased)
    (query_forget setup checks wire route representation created credential view failure erased) work before

omit primitive in
noncomputable def handler {S : Type} (other : QueryImpl (Other E) (StateT S ProbComp))
    (cell : QueryImpl JointKdfRO (StateT RawCtxKdfRequestTable.Table ProbComp)) :
    QueryImpl (Spec E) (StateT (S × RawCtxKdfRequestTable.Table) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler other cell (.inl query)
  | .inr request => RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler other cell (.inr request.address)

omit primitive in
/-- All three views share the SAME literal-address lookup and cache, without adding a typed address or an independent cell table. -/
theorem handler_forget {S A : Type} (other : QueryImpl (Other E) (StateT S ProbComp))
    (cell : QueryImpl JointKdfRO (StateT RawCtxKdfRequestTable.Table ProbComp)) (work : OracleComp (Spec E) A) :
    simulateQ (handler other cell) work =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler other cell) (simulateQ forget work) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  cases query <;> simp only [handler, QueryImpl.compose, forget, simulateQ_spec_query]

variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The complete actual adaptive source has a viewed compiler sharing ONE full76 source memo table, preserving all native and platform results after private-cache erasure. Initial64, typed76 and ordinary76 tags do not affect address equality or any original source effect. -/
theorem cold_table (work : OracleComp (Ambient n source E) Value)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, previous) =
      (fun result => (result.1.1, (result.1.2, result.2.1))) <$>
        (simulateQ (handler (other allocation reserveRegistration reservePeer reserveFrame helper writer)
          (RawCtxKdfRequestTable.memoImpl setup.source))
          ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before)).run (previous, ∅) := by
  rw [handler_forget, program_forget]
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.cold_table setup checks wire route representation
    created credential view failure erased allocation reserveRegistration reservePeer reserveFrame helper writer work before previous

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.query_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.query_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.program_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.program_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.handler_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.handler_forget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.cold_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.cold_table

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient
