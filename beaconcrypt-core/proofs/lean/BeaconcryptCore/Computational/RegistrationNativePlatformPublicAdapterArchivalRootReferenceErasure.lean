-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain
/-! Erasing the private reference-root table recovers the literal complete original Word/native agreement and Current.retention client. The equality is at the free source-oracle program, so native/platform effects and arbitrary original optional replies remain exact. No whole-source or successful-run equation is an assumption. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram (actual track)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
variable {Value : Type} {n : Nat} {KemSK E : Type} {mlSource : RegistrationNativeMldsa.Source}

/-- Recording private root replies forwards the identical original root/native/KEM query and reply. -/
theorem query (query : Old.Domain) (roots : Roots) :
    Prod.fst <$> (actual query).run roots = (Old.query query : OracleComp Old _) := by
  simp only [actual, StateT.run, Functor.map_map, id_map']

/-- Every arbitrary adaptive source program has the exact original result after forgetting only the root-reference table. -/
theorem program (work : OracleComp Old Value) (roots : Roots) :
    Prod.fst <$> (simulateQ actual work).run roots = work := by
  induction work using OracleComp.inductionOn generalizing roots with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    change Prod.fst <$> ((fun reply => (reply, track query reply roots)) <$> (liftM (Old.query query) : OracleComp Old _) >>=
      fun reply => (simulateQ actual (next reply.1)).run reply.2) = _
    simp only [map_bind, bind_map_left, ih]

/-- The complete original native agreement callbacks and Current.retain are recovered jointly, retaining every stateful source effect and actual optional handle. -/
theorem tracked (checks : PqxdhServerAuthExperiment.Checks) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    Prod.fst <$> (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.tracked
      (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks control status authenticated).run roots =
      (do let completed ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
            (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord completed) := by
  have erased := congrArg (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
      (n := n) (source := mlSource) (E := E) (KemSK := KemSK) checks))
    (program (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated) roots)
  rw [simulateQ_map] at erased
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.tracked, StateT.run,
    map_bind, Functor.map_map, id_map']
  simp only [StateT.run] at erased
  rw [← erased, bind_map_left]

/-- The executable reference-only admission/retention client has the literal original full native source behavior after erasing its private root table, with no whole-source correspondence premise. -/
theorem client (checks : PqxdhServerAuthExperiment.Checks) (control : pqxdh.ServerState)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit) (roots : Roots) :
    Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.source
      (n := n) (mlSource := mlSource) (E := E) (KemSK := KemSK) checks)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run roots =
      (do let completed ← simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
            (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord completed) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client_source, tracked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.tracked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.tracked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceErasure.client
