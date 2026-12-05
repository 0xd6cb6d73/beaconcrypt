-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkProvider

/-! Views are local state operations. Every actual disclosure read makes at most one cell request; an optional KEM reveal changes its real provider transcript without random queries. The bounds use the same source runtime and retain every full-state outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec ReadReply readK readG)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}

variable {budget : PqxdhDeploymentInterface.Budget}

/-- One actual read can reveal one root or lineage coordinate. -/
def readCost : Nat := 1

private theorem emit_bound (handle : Handle) :
    (emitHandleH (source := source) (KemSK := KemSK) handle).IsTotalQueryBound readCost := by
  cases handle <;> simp only [emitHandleH, readCost]
  all_goals try trivial
  all_goals
    apply isTotalQueryBound_bind (n₁ := 1) (n₂ := 0)
    · simp [IsTotalQueryBound, isQueryBound_query_iff]
    · intro reply
      cases reply <;> trivial

private theorem read_after_bound
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : NativeH n source P) :
    (readAfterPolicyH (KemSK := KemSK) created credential target transcript request before).IsTotalQueryBound readCost := by
  unfold readAfterPolicyH
  split
  · trivial
  · cases request with
    | identity owner => cases owner <;> trivial
    | mldsa owner => cases owner <;> trivial
    | beacon index field => cases field <;> trivial
    | tokenRoot handle =>
      change (match (before.server.sessions[handle]?).join with
        | none => pure (ReadReply.value none)
        | some ready => emitHandleH (before.roots ready.reference)).IsTotalQueryBound readCost
      split
      · trivial
      · exact emit_bound _
    | tokenInput handle => trivial
    | sendChain owner =>
      change (match kernelH owner before with
        | none => pure (ReadReply.value none)
        | some current => emitHandleH (chainHandle current.send_chain)).IsTotalQueryBound readCost
      split
      · trivial
      · exact emit_bound _
    | receiveChain owner =>
      change (match kernelH owner before with
        | none => pure (ReadReply.value none)
        | some current => emitHandleH (chainHandle current.receive_chain)).IsTotalQueryBound readCost
      split
      · trivial
      · exact emit_bound _
    | skipped owner sequence => trivial

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)

/-- A view query keeps the original current-state mask and makes no oracle request. -/
theorem view_query_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (before : StateH n source P KemSK) :
    ((wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target .view).run before).IsTotalQueryBound 0 := by
  trivial

/-- The actual source read keeps its reached mask and every reply while using at most one cell request. -/
theorem read_query_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request) (before : StateH n source P KemSK) :
    ((wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target
      (.read transcript request)).run before).IsTotalQueryBound readCost := by
  change ((readQueryH ready.initial.created ready.initial.credential target transcript request).run before).IsTotalQueryBound readCost
  simpa only [readQueryH, StateT.run, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
    read_after_bound ready.initial.created ready.initial.credential target transcript request (maskNativeH before.1.1)

/-- An actual private KEM reveal records its real reply but makes no random or cell query. -/
theorem kem_query_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index handle : Nat) (before : StateH n source P KemSK) :
    ((wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target
      (.kem handle)).run before).IsTotalQueryBound 0 := by
  trivial

private theorem readK_bound
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (core : StateG Handle source KemSK) (reply : ReadReply source KemSK)
    (before : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      (readK (ObsT := List (Option Handle)) refused request core reply)).run before).IsTotalQueryBound 0 := by
  cases reply with
  | policy => trivial
  | stopped => trivial
  | value reply => trivial
  | kem handle =>
    cases handle with
    | none => trivial
    | some handle =>
      by_cases same : refused = some handle
      all_goals simp only [readK, same, ↓reduceIte]
      all_goals trivial

/-- The complete readG decision and its actual readK continuation have one total cell-query allowance. -/
theorem read_client_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (core : StateG Handle source KemSK) (before : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      ((readG (ObsT := List (Option Handle)) refused request).run core)).run before).IsTotalQueryBound readCost := by
  change ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
    ((VSpec Handle (List (Option Handle)) source KemSK).query (.read core.ledger.ledger.transcript request) >>=
      readK refused request core)).run before).IsTotalQueryBound readCost
  erw [OracleComp.run_simulateQ_query_bind]
  exact isTotalQueryBound_bind (n₁ := readCost) (n₂ := 0)
    (read_query_cost configuration target ready prepared index core.ledger.ledger.transcript request before)
    (fun result => readK_bound configuration target ready prepared index refused request core result.1 result.2)

/-- The original flat ledger/Word read retains the complete core and Word, with the public readCost at every state. -/
theorem ledger_read_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (index : Nat) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateG Handle source KemSK × StateH n source P KemSK) :
    ((stack
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
        ready.initial.public.serverKeyId bounds (some target.2.val))
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      (.inr request)).run before).IsTotalQueryBound readCost := by
  rcases before with ⟨core, word⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledgerG,
    IsTotalQueryBound, isQueryBound_map_iff] using
    read_client_cost configuration target ready prepared index (some target.2.val) request core word

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.readCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.readCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.view_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.view_query_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_query_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.kem_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.kem_query_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_client_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_client_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_read_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_read_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_query_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.readQueryH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_client_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_query_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_read_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.read_client_cost]
