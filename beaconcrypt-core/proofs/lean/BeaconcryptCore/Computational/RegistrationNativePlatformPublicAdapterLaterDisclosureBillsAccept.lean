-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinishAgreement
/-! Actual Server Accept hash accounting follows the one Init authentication of the literal Current source. Agreement and retention remain source probability programs, entry misses use source coins, and every refusal and replay branch remains. -/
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
    (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify) (reserveRegistration : StateT P ProbComp Bool)
local notation "actualServer" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer
  (n := n) (mlSource := source) (P := P) setup checks representation seed selected pairs publicKey challenge exposed

/-- Every actual Current callback counts only its Init authentication; all other source agreement, retention, state and reservation paths add no shared hash. -/
theorem accept_step_hash (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler
      kdf hmac actualServer crypto verify reserveRegistration query) (if AcceptAuthentication query then 1 else 0) := by
  rcases query with (driver | ready) | side
  · cases driver with
    | inl selected => exact receive_hash kdf hmac selected
    | inr old =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.agreementServer,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal,
        StateT.run, isQueryBoundP_map_iff]
      exact coins_hash _
  · intro before
    exact coins_hash _
  · cases side with
    | view | tick | pin => intro before; trivial
    | authenticate pin packet =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
      exact authentication_hash crypto verify pin packet
    | reserve =>
      intro before
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.side, StateT.run, isQueryBoundP_map_iff]
      exact coins_hash _

/-- The actual complete archival World Server Accept callback has at most one shared Init hash, with every authentication, replay, reservation and agreement refusal retained. -/
theorem accept_hash (packet : registration.InitPacket) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept kdf hmac actualServer
      crypto verify reserveRegistration packet) 1 := by
  intro before
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
  exact (typed_accept_auth_bound packet).simulateQ_run_of_step
    (fun query counted current => by
      simpa only [counted, ite_true] using accept_step_hash setup checks representation seed selected pairs
        publicKey challenge exposed kdf hmac crypto verify reserveRegistration query current)
    (fun query uncounted current => by
      simpa only [uncounted, ite_false] using accept_step_hash setup checks representation seed selected pairs
        publicKey challenge exposed kdf hmac crypto verify reserveRegistration query current) before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_step_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_step_hash

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.accept_hash
