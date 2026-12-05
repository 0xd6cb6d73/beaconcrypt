-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietDispatch
/-! Completed public callbacks preserve the client marker invariant. The local Word facts concern individual query classes and are discharged by the actual tracked Word interpreter; no whole-run premise or stateless Word approximation is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
variable {source : RegistrationNativeMldsa.Source} {Root ObsT WordState A : Type} {KemSK : Type}

/-- The literal read continuation can only ask an optional private KEM query after the read decision. -/
theorem readK_nonread (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (reply : ReadReply source KemSK) :
    (readK (ObsT := ObsT) refused request before reply).AllQueriesSatisfy NonRead := by
  cases reply with
  | policy => simp [readK]
  | stopped => simp [readK]
  | value reply => simp [readK]
  | kem handle =>
    cases handle with
    | none => simp [readK]
    | some handle =>
      by_cases rejected : refused = some handle <;> simp [readK, rejected, NonRead, AllQueriesSatisfy]

variable (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT (WordState × Bool) ProbComp))
variable (free : ∀ query, NonRead query → ∀ before result,
  result ∈ support ((word query).run before) → result.2.2 = before.2)
include free

/-- Source-certified non-read programs retain the external marker and may change every Word field. -/
theorem nonread_marker (work : OracleComp (VSpec Root ObsT source KemSK) A)
    (safe : work.AllQueriesSatisfy NonRead) (before : WordState × Bool)
    (result : A × (WordState × Bool))
    (supported : result ∈ support ((simulateQ word work).run before)) : result.2.2 = before.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst result
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at safe
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind] at supported
    obtain ⟨reply, actual, continuation⟩ := mem_support_bind_peel _ _ supported
    exact (ih reply.1 (safe.2 reply.1) reply.2 result continuation).trans (free query safe.1 before reply actual)

variable (blocked : RatchetChain → Prop)

/-- One exact low callback preserves disclosures/flag after actual view and low Word effects. -/
theorem low_query_inv (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (client : StateG Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client before.2)
    (result : Low.Range query × (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (lowG lastOf scope) word query).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨actual, supported, rfl⟩ := supported
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at supported
  change actual ∈ support (((word .view).run before) >>= fun view =>
    ((word (.low view.1.parsed query)).run view.2) >>= fun reply =>
      pure ((reply.1.1, afterLowG lastOf scope query reply.1.1 reply.1.2 view.1 client), reply.2)) at supported
  obtain ⟨view, viewRun, lowRun⟩ := mem_support_bind_peel _ _ supported
  obtain ⟨reply, replyRun, final⟩ := mem_support_bind_peel _ _ lowRun
  have same := eq_of_mem_support_pure _ final
  subst actual
  have viewMark := free .view (by trivial) before view viewRun
  have replyMark := free (.low view.1.parsed query) (by trivial) view.2 reply replyRun
  change ClientInv blocked (afterLowG lastOf scope query reply.1.1 reply.1.2 view.1 client) reply.2.2
  rw [replyMark, viewMark]
  exact clientInv_extend blocked client _ before.2 prior (low_extends lastOf scope query reply.1.1 reply.1.2 view.1 client)

/-- The original public command handler preserves the invariant through every completed low callback. -/
theorem ledger_command_inv (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (client : StateG Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client before.2)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (ledgerLowG lastOf crypto serverKid bounds) word query).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨completed, actual, rfl⟩ := supported
  have unfolded : ((ledgerLowG lastOf crypto serverKid bounds query).run client) =
      (simulateQ (lowG lastOf (scopeG query client))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P) query).run client.ledger)).run client >>= fun result =>
            pure (result.1.1, {result.2 with ledger := result.1.2}) := rfl
  rw [unfolded, simulateQ_bind, StateT.run_bind, stack_run] at actual
  simp only [simulateQ_pure, StateT.run_pure, bind_map_left, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at actual
  obtain ⟨reached, actual, rfl⟩ := actual
  have kept := OracleComp.simulateQ_run_preserves_inv_of_query
    (stack (lowG lastOf (scopeG query client)) word)
    (fun state => ClientInv blocked state.1 state.2.2)
    (fun query state previous result supported => low_query_inv word free blocked lastOf _ query state.1 state.2 previous result supported)
    _ (client, before) prior reached actual
  exact kept

variable (reads : ∀ transcript request before result,
  result ∈ support ((word (.read transcript request)).run before) →
    ReadSafe blocked before.2 result.2.2 result.1)
include reads

/-- The completed actual read records its returned value or stop before closing the public invariant. -/
theorem read_query_inv (refused : Option Nat) (request : Request)
    (client : StateG Root source KemSK) (before : WordState × Bool)
    (prior : ClientInv blocked client before.2)
    (result : Option (Secret source KemSK) × (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (readG (ObsT := ObsT) refused) word request).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  rw [stack_apply, support_map] at supported
  obtain ⟨completed, actual, rfl⟩ := supported
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_spec_query] at actual
  change completed ∈ support (((word (.read client.ledger.ledger.transcript request)).run before) >>= fun decision =>
    (simulateQ word (readK refused request client decision.1)).run decision.2) at actual
  obtain ⟨decision, readRun, continuation⟩ := mem_support_bind_peel _ _ actual
  have returned : completed.1 ∈ support (readK (ObsT := ObsT) refused request client decision.1) := by
    apply OracleComp.support_simulateQ_run'_subset word _ decision.2
    rw [StateT.run'_eq, support_map]
    exact ⟨completed, continuation, rfl⟩
  have sameMark := nonread_marker word free (readK (ObsT := ObsT) refused request client decision.1)
    (readK_nonread refused request client decision.1) decision.2 completed continuation
  change ClientInv blocked completed.1.2 completed.2.2
  rw [sameMark]
  exact readK_inv blocked refused request client before.2 decision.2.2 decision.1 prior
    (reads _ request before decision readRun) completed.1 returned

/-- Each completed original public command/read closes the same client marker invariant. -/
theorem client_query_inv (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (client : StateG Root source KemSK) (before : WordState × Bool) (prior : ClientInv blocked client before.2)
    (result : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Range query ×
      (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((stack (ledgerG lastOf crypto serverKid bounds refused) word query).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 := by
  cases query with
  | inl query => exact ledger_command_inv word free blocked lastOf crypto serverKid bounds query client before prior result supported
  | inr request => exact read_query_inv word free blocked reads refused request client before prior result supported

/-- Whole adaptive public work inherits the invariant from its checked completed-query clauses. -/
theorem client_program_inv {Value : Type} (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P) Value)
    (client : StateG Root source KemSK) (before : WordState × Bool) (prior : ClientInv blocked client before.2)
    (result : Value × (StateG Root source KemSK × (WordState × Bool)))
    (supported : result ∈ support ((simulateQ (stack (ledgerG lastOf crypto serverKid bounds refused) word) work).run (client, before))) :
    ClientInv blocked result.2.1 result.2.2.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _ (fun state => ClientInv blocked state.1 state.2.2)
    (fun query state previous result supported => client_query_inv word free blocked reads lastOf crypto serverKid bounds refused
      query state.1 state.2 previous result supported) work (client, before) prior result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_nonread' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_nonread

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonread_marker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.nonread_marker

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ledger_command_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ledger_command_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.read_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.client_program_inv
