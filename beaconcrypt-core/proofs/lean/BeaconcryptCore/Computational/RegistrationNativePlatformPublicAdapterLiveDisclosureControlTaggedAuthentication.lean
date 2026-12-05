-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAccepted
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence
/-! The tagged control's actual Init authentication yields the same complete stored Server pin. Success follows from the actual parsed tuple and original callback run; the full pin follows from the actual accepted binding. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup)
variable {n : Nat} {Reader Response : Type}
local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- Every literal authentication result accepts the actual parsed control tuple and retains the exact full Server pin. -/
theorem authenticate (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (packet : registration.InitPacket)
    (identity : PqxdhEd25519EufCma.Ed25519PublicKey) (keys : PqxdhEd25519EufCma.Phase1KeyTuple)
    (identityRead : PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some identity)
    (tupleRead : PqxdhDeploymentPublishedTuple.candidateTuple (RegistrationRootInput.candidate packet) = some keys)
    (before : Server)
    (previous : Unit)
    (result : (RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.authenticate coins (setup sharedTag hmac) codec route
      source.verify before.pin packet).run before).run previous)) :
    ∃ events authenticated, result.1.1 = .ok (events, .Accepted authenticated) ∧ authenticated.binding.server_pin = before.pin ∧
      result.1.2.pin = before.pin ∧ result.1.2.consumed = before.consumed ∧ result.1.2.sessions = before.sessions := by
  simp only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run, map_apply, support_map] at supported
  obtain ⟨drawn, called, returned⟩ := supported
  have original := RegistrationNativePlatformHashReceipt.native_support coins _ drawn.1 previous drawn.2 called
  obtain ⟨events, authenticated, successful⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthSource.world sharedTag hmac codec route before.pin packet identity keys
      identityRead tupleRead before.world.world.1 drawn.1 original
  have actual : (.ok (events, .Accepted authenticated), drawn.1.2) ∈ support
      ((RegistrationWorldAuthentication.begin (setup sharedTag hmac) codec route source.verify before.pin packet).run before.world.world.1) := by
    have same : drawn.1 = (.ok (events, .Accepted authenticated), drawn.1.2) := Prod.ext successful rfl
    rw [← same]
    exact original
  have pin := RegistrationNativePlatformPublicAdapterLiveDisclosureServerPinCoherence.world (setup sharedTag hmac) codec route source.verify before.pin
    packet before.world.world.1 drawn.1.2 events authenticated actual
  refine ⟨events, authenticated, (congrArg (fun value => value.1.1) returned).symm.trans successful, pin, ?_, ?_, ?_⟩
  · rw [← returned]
    rfl
  · rw [← returned]
    rfl
  · rw [← returned]
    rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAuthentication.authenticate
