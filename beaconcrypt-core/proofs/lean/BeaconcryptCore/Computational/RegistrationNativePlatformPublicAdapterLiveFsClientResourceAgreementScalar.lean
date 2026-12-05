-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationAgreementFinish
import BeaconcryptCore.Computational.PqxdhServerAuthSourceCosts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual native Server agreement pays for one scalar generation using its exact authenticated source normalization. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar
open RegistrationAgreementExecutor
/-- The actual native scalar-generation request class. -/
def Generates : Spec.Domain → Prop
  | .generate _ => True
  | _ => False
instance generatesDecidable : DecidablePred Generates := fun query => by
  cases query <;> simp only [Generates] <;> infer_instance
private theorem root_zero (pending : agreement.RootKdfPending) :
    (drive 1 (.RootKdf pending)).IsQueryBoundP Generates 0 := by
  cases requested : pending.request with
  | fail error | div => simp [drive, step, requested, continueWith]
  | ok request =>
    rw [RegistrationAgreementFinish.root_step pending request requested]
    simp [Generates]
private theorem finish_zero (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit)
    (input : PqxdhServerRootPreparation.Inputs registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32) :
    (RegistrationAgreementRoot.finish control authenticated input).IsQueryBoundP Generates 0 := by
  obtain ⟨accepted, acceptedRun⟩ := BeaconcryptCore.PanicFreedom.server_accept_ok control authenticated.registration
    .Fresh authenticated.binding.server_pin.binding
    ⟨input.ephemeral.publicKey, input.ciphertext⟩
    ⟨input.first, input.second, input.third, input.fourth, input.kem⟩
  cases accepted with
  | Err error =>
    simp [RegistrationAgreementRoot.finish, RegistrationAgreementRoot.state, agreement.finish_dh,
      ratchet.RatchetChain.as_bytes, session.RegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, acceptedRun, continueWith, drive, step]
  | Ok pair =>
    rcases pair with ⟨next, pending⟩
    simp only [RegistrationAgreementRoot.finish, RegistrationAgreementRoot.state, agreement.finish_dh,
      ratchet.RatchetChain.as_bytes, bind_tc_ok, session.RegistrationBinding.impl.server_pin,
      session.ServerAuthenticationPin.impl.binding, acceptedRun, continueWith]
    exact root_zero ⟨.Server pending authenticated.binding⟩

private theorem callback_bound (query : (PqxdhServerRootPreparation.Spec registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32).Domain) :
    (RegistrationAgreementRoot.callbacks query).IsQueryBoundP Generates
      (if PqxdhServerAuthSourceCosts.serverClass query = .generate then 1 else 0) := by
  cases query <;> simp [RegistrationAgreementRoot.callbacks, Generates, PqxdhServerAuthSourceCosts.serverClass,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff]

private theorem prefix_bound (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    (simulateQ RegistrationAgreementRoot.callbacks
      (PqxdhServerRootPreparation.collectVerified (E := Unit) (Shared := PqxdhBeaconPhase2Preparation.Word32)
        (RegistrationRootInput.verified packet authenticated))).IsQueryBoundP Generates 1 :=
  RawCtxSourceOpen.simulate_bound _ (fun query => PqxdhServerAuthSourceCosts.serverClass query = .generate) Generates _ _
    (by simpa only [PqxdhServerAuthSourceCosts.collectCap] using
      (PqxdhServerAuthSourceCosts.collect_callbacks (E := Unit) (Shared := PqxdhBeaconPhase2Preparation.Word32)
        (RegistrationRootInput.verified packet authenticated) .generate)) callback_bound

/-- The actual fresh native Server agreement issues at most one scalar-generation request on every source reply path. -/
theorem server_bound (control : pqxdh.ServerState) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) :
    (server control .Fresh authenticated).IsQueryBoundP Generates 1 := by
  rw [RegistrationAgreementRoot.server_normalized control packet authenticated, RegistrationAgreementRoot.normalized]
  simpa only [Nat.add_zero] using isQueryBoundP_bind (n := 1) (m := 0) (prefix_bound packet authenticated)
    (fun result _ => by
      cases result with
      | none => trivial
      | some input => exact finish_zero control authenticated input)

/-- The same source scalar-generation class on the actual opaque Word agreement surface. -/
def WordGenerates (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) : Prop := Generates query.1
instance wordGeneratesDecidable (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) : Decidable (WordGenerates query) :=
  inferInstanceAs (Decidable (Generates query.1))
private theorem realize_bound (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (query : RegistrationAgreementExecutor.Spec.Domain) (marker : RegistrationNativeSecretWord.Word) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate query).run marker).IsQueryBoundP WordGenerates
      (if Generates query then 1 else 0) := by
  cases query <;> simp [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize, StateT.run,
    isQueryBoundP_map_iff, isQueryBoundP_query_iff, WordGenerates, Generates]

private theorem realize_program {Value : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (work : OracleComp RegistrationAgreementExecutor.Spec Value) (cap : Nat) (marker : RegistrationNativeSecretWord.Word)
    (bounded : work.IsQueryBoundP Generates cap) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.realize candidate) work).run marker).IsQueryBoundP WordGenerates cap :=
  bounded.simulateQ_run_of_step
    (fun query selected state => by simpa only [selected, ite_true] using realize_bound candidate query state)
    (fun query unselected state => by simpa only [unselected, ite_false] using realize_bound candidate query state) marker
private theorem bound_of_eq {A B C : Type}
    (left : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec A)
    (right : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec B)
    (first : A → C) (second : B → C) (same : first <$> left = second <$> right) (cap : Nat)
    (bounded : left.IsQueryBoundP WordGenerates cap) : right.IsQueryBoundP WordGenerates cap :=
  (isQueryBoundP_map_iff right second cap).1 ((isQueryBoundP_iff_of_map_eq (p := WordGenerates) same).1 bounded)

/-- The actual fresh Word Server agreement retains the one-scalar source count; the packet is unrestricted normalization metadata. -/
theorem word_server_bound (control : pqxdh.ServerState) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control .Fresh authenticated).IsQueryBoundP WordGenerates 1 := by
  let candidate : PqxdhKemIndCca.MlKemSharedSecret := List.Vector.replicate 32 0
  exact bound_of_eq _ _ RegistrationNativePlatformPublicAdapterArchivalWordAgreement.observe
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.outcome candidate)
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize candidate control .Fresh authenticated) 1
    (realize_program candidate (server control .Fresh authenticated) 1 RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial
      (server_bound control packet authenticated))

/-- Universal classification of the actual native generation request, preventing an empty count predicate. -/
theorem generates_iff (query : RegistrationAgreementExecutor.Spec.Domain) :
    Generates query ↔ ∃ role, query = .generate role := by
  cases query <;> simp [Generates]
  exact ⟨.ServerEphemeral⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.Generates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.Generates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.generatesDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.generatesDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.server_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.server_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.WordGenerates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.WordGenerates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.wordGeneratesDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.wordGeneratesDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.word_server_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.word_server_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.generates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.generates_iff

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.server_bound includes [
  BeaconcryptCore.Computational.RegistrationAgreementRoot.server_normalized,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.prefix_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.finish_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.prefix_bound includes [
  BeaconcryptCore.Computational.PqxdhServerAuthSourceCosts.collect_callbacks,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.callback_bound]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.word_server_bound includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.server_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.realize_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_realize]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.finish_zero includes [
  BeaconcryptCore.PanicFreedom.server_accept_ok,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceAgreementScalar.root_zero]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationAgreementRoot.normalized includes [
  BeaconcryptCore.Computational.RegistrationAgreementRoot.callbacks,
  BeaconcryptCore.Computational.PqxdhServerRootPreparation.collectVerified,
  BeaconcryptCore.Computational.RegistrationAgreementRoot.finish]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationAgreementRoot.finish includes [
  beaconcrypt_core.agreement.finish_dh,
  BeaconcryptCore.Computational.RegistrationAgreementExecutor.drive]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry.server includes [
  beaconcrypt_core.agreement.begin_server_agreement,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive]
