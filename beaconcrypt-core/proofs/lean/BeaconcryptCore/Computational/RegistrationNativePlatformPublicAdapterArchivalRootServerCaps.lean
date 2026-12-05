-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootCapabilities
/-! The actual root-aware Server controller has zero private KEM creations and zero private-key reveals for every possible primitive reply. This all-reply certificate is derived structurally, rather than inferred from real instrumentation erasure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeKemBeaconFootprint (Kind)
open RegistrationNativePlatformPublicAdapterArchivalRootCapabilities (predicate old_bound get_zero modify_zero current_zero)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

private theorem core_zero (checks : Checks) (kind : Kind) (query : RegistrationAgreementExecutor.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks query).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  cases query <;> first
    | exact old_bound kind _ 0 (RegistrationNativeKemServerFootprint.primitive_zero checks kind _)
    | simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, predicate, isQueryBoundP_query_iff]

private theorem agreement_step (checks : Checks) (kind : Kind) (query : RegistrationAgreementExecutor.Spec.Domain) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks query).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement
  exact isQueryBoundP_bind (modify_zero kind _) (fun _ _ => core_zero checks kind query)

/-- Every adaptive actual agreement continuation is quiet for both private KEM capability classes, including arbitrary honest-root replies. -/
theorem agreement_zero (checks : Checks) (kind : Kind) (work : OracleComp RegistrationAgreementExecutor.Spec Value) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks) work).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 :=
  RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false work 0) (agreement_step checks kind)

private theorem begin_zero (checks : Checks) (kind : Kind) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks authenticated).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.begin
  exact isQueryBoundP_bind (get_zero kind) (fun _ _ => agreement_zero checks kind _)

private theorem afterAuthentication_zero (checks : Checks) (kind : Kind) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks authenticated).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication
  apply isQueryBoundP_bind (m := 0) (get_zero kind)
  intro before _reached
  repeat first
    | exact isQueryBoundP_pure _ _ 0
    | exact current_zero kind _
    | (apply isQueryBoundP_bind (m := 0) (current_zero kind .reserve); intro admitted _reached)
    | (apply isQueryBoundP_bind (m := 0) (begin_zero checks kind authenticated); intro completed _reached)
    | split

private theorem afterPin_zero (checks : Checks) (kind : Kind) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks packet pin).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin
  cases pin with
  | fail error | div => trivial
  | ok optional =>
    cases optional with
    | none => trivial
    | some pin =>
      apply isQueryBoundP_bind (m := 0) (current_zero kind (.authenticate pin packet))
      intro checked _reached
      cases checked with
      | fail error | div => trivial
      | ok result =>
        rcases result with ⟨events, outcome⟩
        cases outcome <;> first | exact afterAuthentication_zero checks kind _ | trivial

private theorem accept_zero (checks : Checks) (kind : Kind) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.accept (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks packet).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.accept
  exact isQueryBoundP_bind (current_zero kind .pin) (fun pin _ => afterPin_zero checks kind packet pin)

/-- The complete corrected parsed-attempt/pin/authentication/replay/reservation/agreement/retention client creates no indexed KEM key and reveals no private KEM key under any replies. -/
theorem typed_zero (checks : Checks) (kind : Kind) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks packet).IsQueryBoundP (predicate (KemSK := KemSK) kind) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept
  exact isQueryBoundP_bind (modify_zero kind _) (fun _ _ => accept_zero checks kind packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.agreement_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.agreement_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.typed_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootServerCaps.typed_zero
