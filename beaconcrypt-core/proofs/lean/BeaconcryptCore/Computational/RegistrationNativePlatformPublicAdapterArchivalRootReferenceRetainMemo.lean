-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo
/-! The complete literal Server agreement and one-use retention preserve the same private root memo and root-free token store. Primitive/native state is carried in full separately, and every driver-created reference is derived internally before the actual retention operation. This is an operational persistent-store invariant, not a cryptographic observer interface. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver (Old)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain (Spec)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (Valid)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo (Referenced)
variable {World S A : Type}

abbrev State (World S : Type) := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State ×
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World × S)

def WellFormed (hmac : HmacSha512) (before : State World S) : Prop :=
  Valid hmac before.1 ∧ Referenced before.1 before.2.1

noncomputable def primitive (other : QueryImpl Old (StateT S ProbComp)) :
    QueryImpl Old (StateT (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World × S) ProbComp) :=
  fun query before => (fun actual => (actual.1, (before.1, actual.2))) <$> (other query).run before.2

noncomputable def handler (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp)) :
    QueryImpl Spec (StateT (State World S) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac (primitive other) query
  | .inr ready => fun before => (fun actual => (actual.1, (before.1, (actual.2, before.2.2)))) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before.2.1

private theorem driver_program (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A) :
    simulateQ (handler hmac other) (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac (primitive (World := World) other)) work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
    simulateQ_spec_query, handler]

private theorem driver_store (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : State World S) (result : A × State World S)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler hmac (primitive other)) work).run before)) :
    result.2.2.1 = before.2.1 := by
  refine PqxdhRecordLiftFlat.support_keep_oracle _ (fun current => current.2.1 = before.2.1)
    ?_ work before rfl result supported
  intro query current prior actual called
  cases query with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, StateT.run,
      support_map] at called
    obtain ⟨reply, _queried, same⟩ := called
    cases same
    exact prior
  | inr selected =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.handler, primitive,
      StateT.run, Functor.map_map, support_map] at called
    obtain ⟨reply, _queried, same⟩ := called
    cases same
    exact prior

private theorem store_retained (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (result : RustM (Option Nat) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : Referenced memo before) (recorded : ready.reference ∈ memo.used)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready).run before)) :
    Referenced memo result.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained at supported
  simp only [StateT.run] at supported
  split at supported
  · rw [mem_support_pure_iff] at supported
    cases supported
    exact prior
  · rw [mem_support_pure_iff] at supported
    cases supported
    exact prior
  · rename_i reply after retained
    rw [mem_support_pure_iff] at supported
    cases supported
    exact RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.retain
      memo ready before (.ok (reply, after)) prior recorded retained

/-- The literal one-use retention continuation preserves the coherent memo/store association for every SDK reply. -/
theorem finish (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (entry : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : State World S) (result : RustM (Option Nat) × State World S)
    (prior : WellFormed hmac before)
    (rooted : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.OutcomeRooted before.1 entry)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish entry)).run before)) :
    WellFormed hmac result.2 := by
  cases entry with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | ok outcome =>
    cases outcome with
    | native frame =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact prior
    | completed word completion =>
      cases completion with
      | rejected aborted | beacon ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
        cases supported
        exact prior
      | server ready =>
        simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
          simulateQ_spec_query, handler, StateT.run, support_map] at supported
        obtain ⟨actual, called, same⟩ := supported
        cases same
        exact ⟨prior.1, store_retained before.1 ready before.2.1 actual prior.2 rooted called⟩

/-- The entire actual Server admission, agreement and retention callback derives every new token's memo membership internally. -/
theorem client (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : State World S) (result : RustM (Option Nat) × State World S)
    (prior : WellFormed hmac before)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run before)) :
    WellFormed hmac result.2 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client at supported
  simp only [simulateQ_bind, StateT.run_bind, driver_program, mem_support_bind_iff] at supported
  obtain ⟨actual, called, rest⟩ := supported
  have kept := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.program hmac (primitive other)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated)
    before actual prior.1 called
  have rooted := RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriverMemo.admission hmac (primitive other)
    9 (agreement.begin_server_agreement control status authenticated)
    RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before actual called
  have same := driver_store hmac other
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated) before actual called
  apply finish hmac other actual.1 actual.2 result ?_ rooted rest
  refine ⟨kept.1, ?_⟩
  intro ready recorded
  rw [same] at recorded
  exact (kept.2 ready.reference (prior.2 ready recorded)).1

def cold (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : World) (source : S) : State World S :=
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold cache roots,
    (⟨control, pin, consumed, [], world⟩, source))

/-- Empty actual token/reference histories establish the callback invariant internally, without an incoming consistency premise. -/
theorem cold_client (hmac : HmacSha512) (other : QueryImpl Old (StateT S ProbComp))
    (cache : PqxdhCorrelatedExpand.RootOracle.QueryCache)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (consumed : RegistrationReplaySchedule.State) (world : World) (source : S)
    (status : pqxdh.RegistrationStatus) (authenticated : registration.AuthenticatedInit)
    (result : RustM (Option Nat) × State World S)
    (supported : result ∈ support ((simulateQ (handler hmac other)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated)).run
        (cold cache roots control pin consumed world source))) :
    WellFormed hmac result.2 := by
  apply client hmac other control status authenticated _ result ?_ supported
  constructor
  · intro _ impossible
    cases impossible
  · intro _ impossible
    cases impossible

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.cold_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetainMemo.cold_client
