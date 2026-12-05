-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer
/-! Actual Current retention receives a cleared public agreement plus its root reference. Only the private source service reconstructs the retained native root and executes the original Current.retain operation. The SDK reply remains the same typed optional handle, including refusal, failure and divergence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Outcome observe)
variable {n : Nat} {KemSK E Value : Type} {mlSource : RegistrationNativeMldsa.Source}
abbrev Source := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := mlSource) (E := E) (KemSK := KemSK)
abbrev RetainSpec := Server →ₒ RustM (Option Nat)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec + RetainSpec

def driverLift : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec (OracleComp Spec) :=
  fun query => (Spec.query (.inl query) : OracleComp Spec _)

def native (roots : Roots) (ready : Server) : agreement.ServerAgreement :=
  ⟨ready.agreement.pending, ready.agreement.binding, ⟨roots ready.reference⟩⟩

noncomputable def source (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl Spec (StateT Roots (OracleComp (Source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK))))
  | .inl query => fun roots => simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source query).run roots)
  | .inr ready => fun roots => (fun reply => (reply, roots)) <$>
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (.retain (native roots ready))

def finish : RustM Outcome → OracleComp Spec (RustM (Option Nat))
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.completed _ (.server ready)) => (Spec.query (.inr ready) : OracleComp Spec _)
  | .ok _ => pure (.ok none)

/-- Every actual driver call keeps its original native request instrumentation and whole source effect while placing the root map solely in the private interpretation. -/
theorem driver_source (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec Value) (roots : Roots) :
    (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (simulateQ driverLift work)).run roots =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
        ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source work).run roots) := by
  rw [← QueryImpl.simulateQ_compose, QueryImpl.simulateQ_mapStateTBase_run]
  have same : (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks ∘ₛ driverLift) =
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks).mapStateTBase
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source := by
    funext query previous
    simp only [QueryImpl.compose, driverLift, simulateQ_spec_query, source,
      QueryImpl.mapStateTBase, StateT.run, StateT.mk]
  rw [same]

/-- The reference-only retention continuation executes the literal original Current.retain with the same returned handle and complete private source state. The noncompleted branch condition is derived from actual fresh admission by the consuming entry. -/
theorem finish_source (checks : PqxdhServerAuthExperiment.Checks) (result : RustM Outcome)
    (safe : RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.Safe result) (roots : Roots) :
    (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (finish result)).run roots =
      (fun reply => (reply, roots)) <$>
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord (n := n) (source := mlSource) (E := E) (KemSK := KemSK) (observe roots result) := by
  cases result with
  | fail error => rfl
  | div => rfl
  | ok outcome =>
    cases outcome with
    | completed word completion => cases completion <;> rfl
    | native frame =>
      cases phase : frame.skeleton
      case ServerComplete accepted => exact (safe accepted phase).elim
      all_goals
        simp only [finish, RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
          observe, RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.interpret,
          RawCtxMaterialInterpretation.rust_map_ok, phase,
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finish, simulateQ_pure, StateT.run_pure, map_pure]

def client (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) : OracleComp Spec (RustM (Option Nat)) := do
  let result ← simulateQ driverLift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)
  finish result

noncomputable def tracked (checks : PqxdhServerAuthExperiment.Checks) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) :
    StateT Roots (OracleComp (Source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK))) (RustM (Option Nat)) := fun roots => do
  let result ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
    ((simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.actual
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run roots)
  (fun reply => (reply, result.2)) <$> RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord result.1

/-- Actual Server admission, all source/native agreement callbacks and Current.retain have a root-reference client with the same handle and complete private source state. Fresh-entry support discharges the only local branch condition internally. -/
theorem client_source (checks : PqxdhServerAuthExperiment.Checks) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    (simulateQ (source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks) (client control status authenticated)).run roots =
      (tracked (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks control status authenticated).run roots := by
  have joint := congrArg (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server_source control status authenticated roots)
  rw [simulateQ_map] at joint
  unfold client
  rw [simulateQ_bind, StateT.run_bind, driver_source]
  unfold tracked
  simp only [StateT.run] at joint ⊢
  rw [← joint, bind_map_left]
  apply bind_congr_of_forall_mem_support
  intro result supported
  have mapped := QueryImpl.simulateQ_mapStateTBase_run
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks)
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated) roots
  simp only [StateT.run] at mapped
  rw [mapped] at supported
  have seen : result.1 ∈ support ((simulateQ
      ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
        (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks).mapStateTBase
          RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.source)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)).run' roots) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨result, supported, rfl⟩
  have reachable := support_simulateQ_run'_subset _ _ roots seen
  have safe := RegistrationNativePlatformPublicAdapterArchivalRootReferenceShape.server_safe control status authenticated result.1 reachable
  simpa only [StateT.run] using finish_source (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks result.1 safe result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driver_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driver_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client_source
