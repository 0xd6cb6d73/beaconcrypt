-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptLocal
/-! Actual archival Accept uses local probability computations and one possible authentication hash, so it emits no administrative World capability. All source branches and state updates remain in the same client. -/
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
open PqxdhRecordLiftInterface (effectKind)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env coins)
variable {n : Nat} {X : Type}
private theorem coins_admin (work : ProbComp X) :
    (coins (n := n) work).IsQueryBoundP (fun query => effectKind query = .administrative) 0 := by
  unfold coins
  exact RawCtxSourceOpen.simulate_bound RegistrationWorldCoinCompiler.envCoin (fun _ => False) _ work 0
    (isQueryBoundP_false work 0) (fun query => by
      simp [RegistrationWorldCoinCompiler.envCoin, isQueryBoundP_query_iff, effectKind])
variable {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
private theorem receive_admin (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (selected : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive kdf hmac selected).run before).IsQueryBoundP
      (fun query => effectKind query = .administrative) 0 := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive, StateT.run]
  split
  · split
    · trivial
    · simpa only [isQueryBoundP_map_iff] using coins_admin (n := n) _
  · trivial
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext) (exposed : Bool)
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
local notation "actualServer" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer
  (n := n) (mlSource := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed

private theorem accept_step_admin (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain) :
    (∀ before, ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
      kdf hmac actualServer crypto verify reserveRegistration query).run before).IsQueryBoundP
      (fun query => effectKind query = .administrative) 0) := by
  rcases query with (driver | ready) | side
  · cases driver with
    | inl selected =>
      intro before
      exact receive_admin kdf hmac selected before
    | inr old =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
        StateT.run, isQueryBoundP_map_iff]
      exact coins_admin _
  · intro before
    exact coins_admin _
  · cases side with
    | view | tick | pin => intro before; trivial
    | authenticate pin packet =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
      exact authentication_effect crypto verify pin packet .administrative
    | reserve =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
      exact coins_admin _

/-- The complete actual archival Server Accept makes no administrative World request. The source agreement, entry, retention, reservation and authentication branches discharge this internally without any resource premise. -/
theorem accept_admin (packet : registration.InitPacket)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept kdf hmac actualServer
      crypto verify reserveRegistration packet).run before).IsQueryBoundP
      (fun query => effectKind query = .administrative) 0 := by
  exact (isQueryBoundP_false (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) 0).simulateQ_run_of_step
    (fun _ impossible => impossible.elim)
    (fun query _ current => accept_step_admin setup checks representation seed selected pairs publicKey challenge exposed
      kdf hmac crypto verify reserveRegistration query current) before
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_admin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_admin
