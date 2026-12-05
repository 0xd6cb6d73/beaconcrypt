-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient
/-! Actual pool-free native callbacks compile to one shared canonical full76 cache. Original platform effects are reified as private typed requests whose interpreter calls the original allocator/reserves/helper/writer exactly once; no source-body correspondence or table-independence premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Ambient)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

inductive External (E : Type) where
  | allocate (before : alloc.vec.Vec U8) (capacity : Usize)
  | reserveRegistration
  | reservePeer
  | reserveFrame (capacity : Nat)
  | helper (query : (AdapterRecordHelperRequestMonad.Spec E).Domain)
  | writer (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain)

abbrev ExternalSpec (E : Type) : OracleSpec (External E)
  | .allocate _ _ => RustM (core.result.Result Unit E)
  | .reserveRegistration | .reservePeer => Bool
  | .reserveFrame _ => core.result.Result Unit E
  | .helper query => (AdapterRecordHelperRequestMonad.Spec E).Range query
  | .writer query => (AdapterRegistrationWriterRequestMonad.Spec E).Range query

abbrev Other (E : Type) := unifSpec + ExternalSpec E
abbrev Spec (E : Type) := Other E + JointKdfRO

def coins : QueryImpl unifSpec (OracleComp (Spec E)) := fun query => (Spec E).query (.inl (.inl query))
def cells : QueryImpl JointKdfRO (OracleComp (Spec E)) := fun query => (Spec E).query (.inr query)
def external (query : (ExternalSpec E).Domain) : OracleComp (Spec E) ((ExternalSpec E).Range query) :=
  (Spec E).query (.inl (.inr query))

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (erased : commitment.CommitmentTranscript)

noncomputable def compile : QueryImpl (Ambient n source E)
    (StateT (RegistrationNativeKemServerState.State n source) (OracleComp (Spec E))) :=
  RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambientService coins cells setup checks wire route
    representation created credential view failure (fun before capacity => external (.allocate before capacity))
    (external .reserveRegistration) (external .reservePeer) (fun capacity => external (.reserveFrame capacity)) erased
    (fun query => external (.helper query)) (fun query => external (.writer query))

variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

omit primitive in
noncomputable def other : QueryImpl (Other E) (StateT P ProbComp)
  | .inl query => StateT.lift (unifSpec.query query)
  | .inr (.allocate before capacity) => allocation before capacity
  | .inr .reserveRegistration => reserveRegistration
  | .inr .reservePeer => reservePeer
  | .inr (.reserveFrame capacity) => reserveFrame capacity
  | .inr (.helper query) => helper query
  | .inr (.writer query) => writer query

noncomputable def direct : QueryImpl (Spec E) (StateT P ProbComp) :=
  RawCtxKdfRequestTable.directImpl setup.source (other allocation reserveRegistration reservePeer reserveFrame helper writer)

/-- Interpreting the complete cell compiler with production cells executes the exact original native/Current service and original platform effects. -/
theorem query_source (query : (Ambient n source E).Domain)
    (before : RegistrationNativeKemServerState.State n source) :
    simulateQ (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer)
      ((compile setup checks wire route representation created credential view failure erased query).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambientService
        RegistrationNativePlatformMldsaProgram.coins (fun address => pure (productionStream setup.source.crypto address))
        setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before := by
  have law := RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_interpret
    (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer) coins cells setup checks wire route representation
    created credential view failure (fun before capacity => external (.allocate before capacity))
    (external .reserveRegistration) (external .reservePeer) (fun capacity => external (.reserveFrame capacity)) erased
    (fun query => external (.helper query)) (fun query => external (.writer query)) query
  have coinLaw : (fun query => simulateQ (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer)
      (coins (E := E) query)) = RegistrationNativePlatformMldsaProgram.coins (Platform := P) := by
    funext query
    simp only [coins, direct, simulateQ_spec_query, RawCtxKdfRequestTable.directImpl, other]
    rfl
  rw [coinLaw] at law
  have normalized := congrFun law before
  simp only [cells, external, direct, RawCtxKdfRequestTable.directImpl, other,
    simulateQ_spec_query, RegistrationNativePlatformInterpret.state] at normalized
  convert normalized using 1 <;> rfl

/-- Every adaptive current-source continuation retains the same complete native and platform execution under the shared production-cell compiler. -/
theorem program_source (work : OracleComp (Ambient n source E) Value)
    (before : RegistrationNativeKemServerState.State n source) :
    simulateQ (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer)
      ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambientService
        RegistrationNativePlatformMldsaProgram.coins (fun address => pure (productionStream setup.source.crypto address))
        setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before := by
  exact simulateQ_StateT_compose (compile setup checks wire route representation created credential view failure erased)
    (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer)
    (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambientService
      RegistrationNativePlatformMldsaProgram.coins (fun address => pure (productionStream setup.source.crypto address))
      setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    (query_source setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer) work before

/-- The original complete pool-free source observation is the compiled whole native/platform computation at production cells, before adding or erasing any private table. -/
theorem native_source (work : OracleComp (Ambient n source E) Value)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, previous) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (direct setup allocation reserveRegistration reservePeer reserveFrame helper writer)
          ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before)).run previous := by
  have sourceLaw := program_source setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer work before
  rw [sourceLaw]
  have handlers : RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer =
      fun query => RegistrationNativePlatformPackedState.pack
        (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambientService
          RegistrationNativePlatformMldsaProgram.coins (fun address => pure (productionStream setup.source.crypto address))
          setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query) := by
    funext query
    exact (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellAmbient.ambient_source setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).symm
  rw [handlers, ← RegistrationNativePlatformPackedState.simulate_pack]
  rfl

/-- ONE canonical full76 source table serves the complete actual adaptive initial/ongoing/native ambient run from empty cache. Erasure preserves the ENTIRE original native and platform result, including every allocator/writer poststate and counter; table sampling is a separately scoped comparison interpretation. -/
theorem cold_table (work : OracleComp (Ambient n source E) Value)
    (before : RegistrationNativeKemServerState.State n source) (previous : P) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run (before, previous) =
      (fun result => (result.1.1, (result.1.2, result.2.1))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
          (other allocation reserveRegistration reservePeer reserveFrame helper writer) (RawCtxKdfRequestTable.memoImpl setup.source))
          ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before)).run (previous, ∅) := by
  rw [native_source setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer work before previous]
  have shared : RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler
      (other allocation reserveRegistration reservePeer reserveFrame helper writer) (RawCtxKdfRequestTable.memoImpl setup.source) =
      RawCtxKdfRequestTable.tableImpl setup.source (other allocation reserveRegistration reservePeer reserveFrame helper writer) := by
    funext query state
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterArchivalSymmetricCellTable.handler,
      RawCtxKdfRequestTable.tableImpl, StateT.run, bind_pure_comp]
  rw [shared]
  have complete := RawCtxKdfRequestTable.table_complete setup.source
    (other allocation reserveRegistration reservePeer reserveFrame helper writer)
    ((simulateQ (compile setup checks wire route representation created credential view failure erased) work).run before) previous ∅
    (RawCtxKdfRequestTable.consistent_empty setup.source)
  unfold direct
  rw [complete, Functor.map_map]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.cold_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient.cold_table

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient
