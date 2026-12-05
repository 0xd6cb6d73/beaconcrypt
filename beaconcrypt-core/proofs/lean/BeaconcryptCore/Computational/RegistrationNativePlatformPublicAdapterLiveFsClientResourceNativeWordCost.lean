-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbientSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement
/-! The ordinary native/encapsulation fee of the actual Word AST. Family/root/HMAC challenger costs retain their separate existing ledgers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {KemSK E Value : Type} {source : RegistrationNativeMldsa.Source}
local notation "Spec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
/-- Native/encapsulation sampling only; root-family and public-HMAC ledgers remain separate. -/
def cost (qSign : Nat) (caps : Caps) (qEncap : Nat) : (Spec).Domain → Nat
  | .inl query => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost qSign caps query
  | .inr (.inl (.inl query)) => RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost (n := n) (source := source) (E := E) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost (n := n) (source := source) (E := E) qSign caps) qEncap (.inr query)
  | .inr (.inl (.inr _)) | .inr (.inr _) => 0
private def agreementCost (qEncap : Nat) (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) : Nat :=
  (if RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.WordGenerates query then 32 else 0) +
    if RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.counted query then qEncap else 0
private theorem core_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected)
      (agreementCost qEncap selected) := by
  rcases selected with ⟨query, word⟩
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceModeReserved.localCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeScalar.serverCost,
    agreementCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.WordGenerates,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.Generates,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.counted,
    RegistrationAgreementKemBounds.counted, Weighted, isQueryBound_query_iff]
  rename_i key
  cases key <;> simp [simulateQ_map,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel]
  split <;> simp [isQueryBound_map_iff, isQueryBound_query_iff]
private theorem modify_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify (E := E) (KemSK := KemSK) change) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put, cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost, Weighted, isQueryBound_query_bind_iff]
private theorem agreement_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (selected : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks selected)
      (agreementCost qEncap selected) := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, Nat.zero_add] using
    PqxdhRecordLiftCtxProgramBounds.weighted_bind (cost qSign caps qEncap) _ _ 0 (agreementCost qEncap selected)
      (modify_fee qSign caps qEncap _) (fun _ => core_fee qSign caps qEncap checks selected)
private theorem agreement_program_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec Value) (cap : Nat)
    (bounded : Weighted (agreementCost qEncap) work cap) :
    Weighted (cost qSign caps qEncap)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks) work) cap :=
  PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ work cap bounded (agreement_fee qSign caps qEncap checks)
/-- The actual fresh Server agreement derives its 32-byte scalar and one encapsulation allowance from the source counts, with no caller cap. -/
theorem server_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (control : pqxdh.ServerState) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Weighted (cost qSign caps qEncap)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks)
        (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated)) (32 + qEncap) := by
  apply agreement_program_fee qSign caps qEncap checks
  have scalar := PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 32 _ 1
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.word_server_bound control packet authenticated)
  have getter := PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ qEncap _ 1
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.server_bound control .Fresh authenticated)
  change Weighted
    (fun query => (if RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.WordGenerates query then 32 else 0) +
      if RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.counted query then qEncap else 0) _ _
  simpa only [Nat.mul_one] using PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ _ _ _ scalar getter
private theorem get_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get (n := n) (source := source) (E := E) (KemSK := KemSK)) 0 := by
  simp [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost, Weighted]
private theorem current_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current (n := n) (source := source) (KemSK := KemSK) query)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.currentCost qSign caps query) := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, cost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost] using
      RegistrationNativeWeightedContext.query_bound (cost (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap) (.inl (.inr query))
private theorem bind_zero {A B : Type} (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (work : OracleComp Spec A) (next : A → OracleComp Spec B) (cap : Nat)
    (firstBound : Weighted (cost qSign caps qEncap) work 0)
    (rest : ∀ value, Weighted (cost qSign caps qEncap) (next value) cap) :
    Weighted (cost qSign caps qEncap) (work >>= next) cap := by
  simpa only [Nat.zero_add] using PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 0 cap firstBound rest
private theorem begin_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated)
      (32 + qEncap) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.begin
  apply bind_zero qSign caps qEncap _ _ (32 + qEncap) (get_fee qSign caps qEncap)
  intro before
  split
  · trivial
  · exact server_fee qSign caps qEncap checks before.server.control packet authenticated
private theorem finish_fee (qSign : Nat) (caps : Caps) (qEncap : Nat)
    (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord (n := n) (source := source) (E := E) (KemSK := KemSK) result) 0 := by
  cases result with
  | fail error | div => trivial
  | ok frame =>
    rcases frame with ⟨phase, word⟩
    cases phase <;> first | trivial | exact current_fee qSign caps qEncap _
private theorem retained_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated >>=
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord) (32 + qEncap) := by
  simpa only [Nat.add_zero] using PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ (32 + qEncap) 0
    (begin_fee qSign caps qEncap checks packet authenticated) (finish_fee qSign caps qEncap)
private theorem after_authentication_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated)
      (caps.registration + (32 + qEncap)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication
  apply bind_zero qSign caps qEncap _ _ (caps.registration + (32 + qEncap)) (get_fee qSign caps qEncap)
  intro before
  split
  · trivial
  · refine PqxdhRecordLiftCtxProgramBounds.weighted_bind (cost qSign caps qEncap) _ _ caps.registration (32 + qEncap)
      (current_fee (n := n) (source := source) (E := E) (KemSK := KemSK) qSign caps qEncap .reserve) ?_
    intro admitted
    split
    · exact retained_fee qSign caps qEncap checks packet authenticated
    · trivial
private theorem after_pin_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet pin)
      (64 + (caps.registration + (32 + qEncap))) := by
  cases pin with
  | fail error | div => trivial
  | ok optional =>
    cases optional with
    | none => trivial
    | some pin =>
      dsimp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin]
      refine PqxdhRecordLiftCtxProgramBounds.weighted_bind (cost qSign caps qEncap) _ _ 64 (caps.registration + (32 + qEncap))
        (current_fee qSign caps qEncap (.authenticate pin packet)) ?_
      intro checked
      cases checked with
      | fail error | div => trivial
      | ok result =>
        rcases result with ⟨events, result⟩
        cases result <;> first | trivial | exact after_authentication_fee qSign caps qEncap checks packet _

private theorem accept_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet)
      (64 + (caps.registration + (32 + qEncap))) := by
  exact bind_zero qSign caps qEncap _ _ _ (current_fee qSign caps qEncap .pin)
    (after_pin_fee qSign caps qEncap checks packet)

/-- The complete actual typed Accept has one authentication hash, one reservation, one scalar and at most one encapsulation fee, including every rejection and error. -/
theorem typedAccept_fee (qSign : Nat) (caps : Caps) (qEncap : Nat) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) :
    Weighted (cost qSign caps qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet)
      (64 + (caps.registration + (32 + qEncap))) := by
  exact bind_zero qSign caps qEncap _ _ _ (modify_fee qSign caps qEncap _)
    (fun _ => accept_fee qSign caps qEncap checks packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.server_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.server_fee

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.typedAccept_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.typedAccept_fee

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.server_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.word_server_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceGetterAgreement.server_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.typedAccept_fee includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.server_fee,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.accept]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord]
