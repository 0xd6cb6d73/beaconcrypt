-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptCallback
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback
/-! Every actual public callback retains full source state under the concrete selective-hidden backend, with original refusals and one-use material behavior. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformSecretWordOrdinary (State evaluate)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (route : RawCtxServerRouting.SenderDecoder) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- The complete corrected public callback switch runs the same actual hidden backend and full source poststate. -/
theorem handler (query : TypedSpec.Domain) (before : State source Platform) :
    simulateQ ((RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate))
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (evaluate candidate before))) =
      Prod.map id (evaluate candidate) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
          ((RegistrationNativePlatformSecretWordFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before) := by
  by_cases ordinary : RegistrationNativePlatformSecretWordOrdinary.Ordinary query
  · rw [RegistrationNativePlatformSecretWordFrontend.ordinary setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query ordinary]
    simpa only [QueryImpl.simulateQ_compose, simulateQ_map] using
      congrArg (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler
        (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge))
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization.handler_source
          setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer candidate query ordinary before)
  · cases query with
    | inl coin => exact (ordinary trivial).elim
    | inr query => cases query with
      | accept packet =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptCallback.accept
          setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar
          route selected pairs publicKey challenge packet before
      | build handle application =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback.build
          setup source sign view failure allocation erased helper writer reservePeer candidate seed scalar
          wire route selected pairs publicKey challenge handle application before
      | finish index packet =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback.finish
          setup wire source candidate seed scalar route sign selected pairs publicKey challenge index packet before
      | _ => exact (ordinary trivial).elim
#guard_full_output_values handler includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOrdinaryRealization.handler_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAcceptCallback.accept, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildCallback.build, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback.finish]
#guard_full_output_values handler excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback.handler
