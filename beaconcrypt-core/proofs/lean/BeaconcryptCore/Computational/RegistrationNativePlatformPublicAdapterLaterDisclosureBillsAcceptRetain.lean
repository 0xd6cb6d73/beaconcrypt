-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAcceptLocal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsDriverCoins
/-! Actual archival Server retention keeps the bounded native entry driver and pure replay-aware retention. All source errors, missing completion and optional retention outcomes remain in the same client. -/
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


private noncomputable def retainStep :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.Spec
      (StateT (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.Env n)) := fun query =>
  RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler setup.source hmac actualServer crypto verify
    reserveRegistration (.inl query)

local notation "retaining" => retainStep (n := n) (source := source) (P := P) setup checks representation seed
  selected pairs publicKey challenge exposed hmac crypto verify reserveRegistration
local notation "handling" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler setup.source hmac
  actualServer crypto verify reserveRegistration

private theorem retain_finish_coins (result : RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ retaining (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish result)).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) 0 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish
  split
  all_goals first
    | (simp only [simulateQ_pure, StateT.run_pure]; trivial)
    | (simp only [simulateQ_spec_query, retainStep,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler]
       exact retained_effect _ .coin before)

variable (qEncap : Nat)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)

include encapBound in
private theorem retain_driver_coins (fuel : Nat)
    (frame : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Frame)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ retaining (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.drive fuel frame))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (fuel * (32 + qEncap) + 108) := by
  have same : retaining ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.handler setup.source hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftOld actualServer) := by
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift,
      simulateQ_spec_query, retainStep, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.acceptHandler]
  rw [← QueryImpl.simulateQ_compose, same]
  exact driver_server_coins setup checks representation seed selected pairs publicKey challenge exposed hmac qEncap encapBound fuel frame before

include encapBound in
private theorem retain_entry_coins (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ retaining (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (9 * (32 + qEncap) + 108) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.admission
  split
  · exact retain_driver_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
      reserveRegistration qEncap encapBound 9 _ before
  · simp only [simulateQ_pure, StateT.run_pure]; trivial
  · simp only [simulateQ_pure, StateT.run_pure]; trivial

include encapBound in
/-- The actual Current retention client derives its complete entry/retention coin allowance from the original encapsulation sampler; admission failure and every retention outcome remain in the same program. -/
theorem retain_client_coins (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P) :
    ((simulateQ handling (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = .coin) (9 * (32 + qEncap) + 108) := by
  have same : handling ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift = retaining := by
    funext query
    simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
      simulateQ_spec_query, retainStep]
  rw [← QueryImpl.simulateQ_compose, same]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client
  simp only [simulateQ_bind, StateT.run_bind]
  rw [← Nat.add_zero (9 * (32 + qEncap) + 108)]
  apply isQueryBoundP_bind (retain_entry_coins setup checks representation seed selected pairs publicKey challenge exposed
    hmac crypto verify reserveRegistration qEncap encapBound control status authenticated before)
  intro result _
  exact retain_finish_coins setup checks representation seed selected pairs publicKey challenge exposed hmac crypto verify
    reserveRegistration result.1 result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retain_client_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.retain_client_coins
