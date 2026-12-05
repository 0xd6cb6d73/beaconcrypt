-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptRetain
/-! Operational coin accounting for the complete actual archival Server Accept. Stored pin reads, verification and replay retention are pure; reservation uses its original sampler and agreement keeps the actual bounded driver. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.authEnv
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
local notation "actualServer" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer
  (n := n) (mlSource := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed


local notation "handling" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler setup.source hmac
  actualServer crypto verify reserveRegistration
variable (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)

include encapBound in
private theorem begin_coins (authenticated : registration.AuthenticatedInit)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ handling (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (9 * (32 + qEncap) + 108) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin
  simp only [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query]
  rw [← Nat.zero_add (9 * (32 + qEncap) + 108)]
  apply isQueryBoundP_bind (n := 0) (m := 9 * (32 + qEncap) + 108)
  · trivial
  · intro viewed _
    split
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
    · exact retain_client_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
        reserveRegistration qEncap encapBound _ .Fresh authenticated _

variable (qRegistration : Nat)
    (registrationBound : ∀ previous, (reserveRegistration.run previous).IsTotalQueryBound qRegistration)

include registrationBound in
private theorem reservation_coins
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((handling (.inr .reserve)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) qRegistration := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
  exact RegistrationWorldCoinCompiler.env_bound _ qRegistration (registrationBound before.platform) .coin

include encapBound registrationBound in
private theorem after_auth_coins (authenticated : registration.AuthenticatedInit)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ handling (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (qRegistration + (9 * (32 + qEncap) + 108)) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication
  simp only [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query]
  rw [← Nat.zero_add (qRegistration + (9 * (32 + qEncap) + 108))]
  apply isQueryBoundP_bind (n := 0) (m := qRegistration + (9 * (32 + qEncap) + 108))
  · trivial
  · intro viewed _
    split
    · simp only [simulateQ_pure, StateT.run_pure]; trivial
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      apply isQueryBoundP_bind (reservation_coins setup checks representation seed selected pairs publicKey challenge exposed
        hmac crypto verify reserveRegistration qRegistration registrationBound viewed.2)
      intro admitted _
      split
      · exact begin_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
          reserveRegistration qEncap encapBound authenticated admitted.2
      · simp only [simulateQ_pure, StateT.run_pure]; trivial

include encapBound registrationBound in
private theorem after_pin_coins (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ handling (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (qRegistration + (9 * (32 + qEncap) + 108)) := by
  cases pin with
  | fail error | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_pure, StateT.run_pure]
    trivial
  | ok optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_pure, StateT.run_pure]
      trivial
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_bind, StateT.run_bind,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query]
      rw [← Nat.zero_add (qRegistration + (9 * (32 + qEncap) + 108))]
      apply isQueryBoundP_bind (n := 0) (m := qRegistration + (9 * (32 + qEncap) + 108))
      · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
        exact authentication_effect (n := n) crypto verify pin packet .coin
      · rintro ⟨checked, current⟩ _
        cases checked with
        | fail error | div => simp only [simulateQ_pure, StateT.run_pure]; trivial
        | ok result =>
          rcases result with ⟨events, result⟩
          cases result with
          | Accepted authenticated =>
            exact after_auth_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
              reserveRegistration qEncap encapBound qRegistration registrationBound authenticated current
          | _ => simp only [simulateQ_pure, StateT.run_pure]; trivial

include encapBound registrationBound in
/-- The complete actual archival Server Accept derives its coin allowance from the original encapsulation and registration-reservation samplers, including failed pin/authentication/replay/admission and retention paths. -/
theorem accept_coins (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept setup.source hmac actualServer crypto verify
      reserveRegistration packet).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (qRegistration + (9 * (32 + qEncap) + 108)) := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
  simp only [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
    simulateQ_spec_query]
  rw [← Nat.zero_add (qRegistration + (9 * (32 + qEncap) + 108))]
  apply isQueryBoundP_bind (n := 0) (m := qRegistration + (9 * (32 + qEncap) + 108))
  · trivial
  · intro stepped _
    unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept
    simp only [simulateQ_bind, StateT.run_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
      simulateQ_spec_query]
    rw [← Nat.zero_add (qRegistration + (9 * (32 + qEncap) + 108))]
    apply isQueryBoundP_bind (n := 0) (m := qRegistration + (9 * (32 + qEncap) + 108))
    · trivial
    · intro pinned _
      exact after_pin_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
        reserveRegistration qEncap encapBound qRegistration registrationBound packet pinned.1 pinned.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_coins
