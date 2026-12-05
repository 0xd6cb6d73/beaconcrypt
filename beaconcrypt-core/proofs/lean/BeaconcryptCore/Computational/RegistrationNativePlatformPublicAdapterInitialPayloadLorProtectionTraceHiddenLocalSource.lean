-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation
/-! Optional local-owner materialization and the full Beacon root preparation follow the actual hidden source with their same indexed provider and optional prepared reply. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation (nativeImpl wordImpl)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
/-- Literal realization commutes with the exact optional ordinary-owner translation under the actual hidden backend. -/
theorem local_dictionary (localScalar : Option PqxdhJointGapDh.ScalarBytes) :
    nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar =
    wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar ∘ₛ
      RegistrationNativeSecretWordServerSource.realize candidate := by
  cases localScalar with
  | none =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.local_dictionary
      setup wire route sign seed scalar candidate selected pairs publicKey challenge false
  | some localScalar =>
    have baseSource := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.local_dictionary (n := n)
      setup wire route sign seed scalar candidate selected pairs publicKey challenge false
    dsimp only [nativeImpl, wordImpl]
    rw [baseSource]
    funext query
    have translated := congrArg (simulateQ (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordInterface.liftLocal false))
      (congrFun (RegistrationNativeSecretWordCheckedOrdinary.ordinary_realize setup localScalar candidate) query)
    simpa only [QueryImpl.apply_compose, QueryImpl.simulateQ_compose] using translated
/-- The full actual Beacon root client keeps its optional locally supplied descriptor and complete hidden backend after Word evaluation. -/
theorem beacon (localScalar : Option PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (pending : RegistrationNativeSecretWordBeaconPrepare.Prepared registration.AuthenticatedResponse) :
    simulateQ (nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
      (simulateQ RegistrationBeaconReferenceCompiler.prepare
        (RegistrationBeaconReferenceRoot.client authenticated (RegistrationNativeSecretWordBeaconPrepare.eval candidate pending))) =
    RegistrationNativeSecretWordBeaconRoot.restore candidate <$>
      simulateQ (wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
        (simulateQ RegistrationNativeSecretWordInterface.prepare (RegistrationNativeSecretWordBeaconRoot.client authenticated pending)) := by
  simp only [RegistrationBeaconReferenceRoot.client, RegistrationNativeSecretWordBeaconRoot.client,
    bind_pure_comp, simulateQ_map, simulateQ_spec_query]
  rw [← RegistrationNativeSecretWordBeaconRoot.message_eval candidate pending,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.preparation_source
      setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar]
  simp only [Functor.map_map]
  congr 1
  funext reply
  cases reply <;> rfl
#guard_full_output_values local_dictionary includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.local_dictionary, RegistrationNativeSecretWordCheckedOrdinary.ordinary_realize]
#guard_full_output_values beacon includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.preparation_source, RegistrationNativeSecretWordBeaconRoot.message_eval]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.local_dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.local_dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.beacon
