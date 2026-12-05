-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient
/-! The actual typed Server word callback carries its honest-root family allowance through pin, authentication, replay, native request logging, stateful reservation and one-use retention. These root-call caps are independent of ordinary sampler and deterministic byte bills. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec RootQuery)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}

private theorem modify_roots (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify (E := E) (KemSK := KemSK) change).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put, isQueryBoundP_query_bind_iff,
    isQueryBoundP_query_iff, RootQuery]

private theorem core_roots (checks : PqxdhServerAuthExperiment.Checks)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) (if RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root selected then 1 else 0) := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, RootQuery,
    RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root, RegistrationAgreementRootBounds.counted,
    isQueryBoundP_query_iff]
  rename_i key
  cases key <;> simp [simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel]
  split <;> simp [isQueryBoundP_map_iff, isQueryBoundP_query_iff, RootQuery]

/-- Actual native request-history bookkeeping contributes no extra family call around the honest agreement primitive. -/
theorem agreement_roots (checks : PqxdhServerAuthExperiment.Checks)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) (if RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root selected then 1 else 0) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement
  simpa only [Nat.zero_add] using isQueryBoundP_bind (modify_roots _) (fun _ _ => core_roots checks selected)

/-- Every adaptive agreement program retains its honest-root cap through the actual native callback compiler. -/
theorem program_roots (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (cap : Nat)
    (bounded : work.IsQueryBoundP RegistrationNativePlatformPublicAdapterArchivalWordQueries.Root cap) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks) work).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) cap :=
  bounded.simulateQ_of_step
    (fun query counted => by simpa only [counted, ite_true] using agreement_roots (n := n) (source := source) (E := E) (KemSK := KemSK) checks query)
    (fun query uncounted => by simpa only [uncounted, ite_false] using agreement_roots (n := n) (source := source) (E := E) (KemSK := KemSK) checks query)

private theorem get_roots :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get (n := n) (source := source) (E := E) (KemSK := KemSK)).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, isQueryBoundP_query_iff, RootQuery]

private theorem current_roots (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (n := n) (source := source) (KemSK := KemSK) query).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, isQueryBoundP_query_iff, RootQuery]

/-- Actual replay-controlled entry makes at most one root query, including every failed or rejected primitive continuation. -/
theorem begin_roots (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.begin
  apply isQueryBoundP_bind (m := 1) get_roots
  intro before _
  split
  · trivial
  · exact program_roots checks _ 1 (RegistrationNativePlatformPublicAdapterArchivalWordQueries.server_roots _ _ _)

private theorem finish_roots (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord (n := n) (source := source) (E := E) (KemSK := KemSK) result).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 0 := by
  cases result with
  | fail error | div => trivial
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> first | trivial | exact current_roots _

/-- Replay membership and actual stateful reservation/retention do not enlarge the complete Server root allowance. -/
theorem afterAuthentication_roots (checks : PqxdhServerAuthExperiment.Checks) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  apply isQueryBoundP_bind (m := 1) get_roots
  intro before _
  split
  · trivial
  · apply isQueryBoundP_bind (m := 1) (current_roots _)
    intro admitted _
    split
    · exact isQueryBoundP_bind (begin_roots checks authenticated) (fun result _ => finish_roots result)
    · trivial

/-- Mandatory authentication and all pin/failure branches retain the same one-root allowance. -/
theorem afterPin_roots (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet pin).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  cases pin with
  | fail error | div => trivial
  | ok optional =>
    cases optional with
    | none => trivial
    | some pin =>
      unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin
      apply isQueryBoundP_bind (m := 1) (current_roots _)
      intro checked _
      cases checked with
      | fail error | div => trivial
      | ok output =>
        rcases output with ⟨events, result⟩
        cases result <;> first | trivial | exact afterAuthentication_roots checks _

/-- Complete actual pin/auth/replay/reserve/retain word Accept makes at most one honest root callback. -/
theorem accept_roots (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.accept
  exact isQueryBoundP_bind (current_roots .pin) (fun pin _ => afterPin_roots checks packet pin)

/-- The typed source attempt counter adds no root call; the complete candidate-free Server callback has the derived cap1. -/
theorem typedAccept_roots (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet).IsQueryBoundP
      (RootQuery (KemSK := KemSK)) 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept
  exact isQueryBoundP_bind (modify_roots _) (fun _ _ => accept_roots checks packet)

/-- The actual complete typed Server family reduction needs at most one family query, for any concrete ordinary sampler and complete private state observer. -/
theorem typedAccept_family {S : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (observe : RustM (Option Nat) → S → Bool) :
    (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client hmac ordinary initial
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) observe).IsQueryBoundP
        PqxdhCorrelatedExtractQueryBounds.IsFamily 1 :=
  RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client_family hmac ordinary initial _ observe 1
    (typedAccept_roots checks packet)

/-- Actual typed Server reduction carries its derived one-family-query challenger bills and128/64-byte family operands; ordinary sampler coins remain explicitly certified. -/
theorem typedAccept_experiment_bills {S : Type} (hmac : PqxdhSecretInputKdf.HmacSha512)
    (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (initial : ProbComp S) (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket)
    (observe : RustM (Option Nat) → S → Bool) (qCoins : Nat)
    (coins : (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client hmac ordinary initial
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) observe).IsQueryBoundP
        PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins) :
    let client := RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.client hmac ordinary initial
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet) observe
    (PqxdhCorrelatedExtractFamily.realGame hmac client).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame client).IsTotalQueryBound (qCoins + 64) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0) client 128 ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0) client 64 := by
  simpa only [Nat.mul_one] using RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.experiment_bills
    hmac ordinary initial _ observe qCoins 1 coins (typedAccept_roots checks packet)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.agreement_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.agreement_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.program_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.begin_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.begin_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.afterAuthentication_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.afterAuthentication_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.afterPin_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.afterPin_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.accept_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.accept_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds.typedAccept_experiment_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerBounds
