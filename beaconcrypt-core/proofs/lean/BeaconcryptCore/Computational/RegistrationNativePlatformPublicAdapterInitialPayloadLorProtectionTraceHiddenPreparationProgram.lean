-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildSource
import BeaconcryptCore.Computational.RegistrationNativeSecretWordServerRoot
/-! Actual hidden preparation is the exact echo capability used by symbolic root construction; no demand or successful Build is required. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (marked : Bool)
local notation "wordImpl" => handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordInterface.liftLocal marked
local notation "nativeImpl" => (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked
/-- Actual symbolic preparation follows exactly the native callback and annotates only its queried reference. -/
theorem annotation_dictionary :
    wordImpl ∘ₛ RegistrationNativeSecretWordInterface.prepare =
    (nativeImpl ∘ₛ RegistrationBeaconReferenceCompiler.prepare) ∘ₛ RegistrationNativeSecretWordServerRoot.annotation candidate := by
  funext message before
  simp only [QueryImpl.apply_compose, RegistrationNativeSecretWordServerRoot.annotation,
    RegistrationNativeSecretWordInterface.prepare, RegistrationBeaconReferenceCompiler.prepare,
    RegistrationNativeSecretWordInterface.liftLocal, RegistrationNativePublicFrontend.liftLocal,
    RegistrationNativeSecretWordCheckedFrontend.realization, simulateQ_map, simulateQ_spec_query, handler]
  simp only [Functor.map_map, Option.map_map, Function.comp_def]
  rfl
/-- The actual native preparation already echoes only its own query, so explicit echo does not change any reply or source state. -/
theorem echo_dictionary :
    (nativeImpl ∘ₛ RegistrationBeaconReferenceCompiler.prepare) ∘ₛ RegistrationNativeSecretWordServerRoot.nativeEcho =
      nativeImpl ∘ₛ RegistrationBeaconReferenceCompiler.prepare := by
  funext message before
  simp only [QueryImpl.apply_compose, RegistrationNativeSecretWordServerRoot.nativeEcho,
    RegistrationBeaconReferenceCompiler.prepare, RegistrationNativePublicFrontend.liftLocal,
    RegistrationNativeSecretWordCheckedFrontend.realization, simulateQ_map, simulateQ_spec_query, handler]
  simp only [Functor.map_map, Option.map_map, Function.comp_def]
  rfl
/-- The actual native Server root capability equals its symbolic one with the same hidden preparation/cache state and optional refusal. -/
theorem server {Reader E : Type} (binding : session.RegistrationBinding)
    (collected : RegistrationNativeSecretWordServerCollect.Input Reader E PqxdhJointIdentity.PeerEncoding) :
    simulateQ nativeImpl
      (simulateQ RegistrationBeaconReferenceCompiler.prepare
        (RegistrationServerReferenceRoot.client binding (RegistrationNativeSecretWordServerCollect.eval candidate collected))) =
    RegistrationNativeSecretWordServerRoot.restore candidate <$>
      simulateQ wordImpl (simulateQ RegistrationNativeSecretWordInterface.prepare
        (RegistrationNativeSecretWordServerRoot.client binding collected)) := by
  have source := congrArg (simulateQ (nativeImpl ∘ₛ RegistrationBeaconReferenceCompiler.prepare))
    (RegistrationNativeSecretWordServerRoot.client_source candidate binding collected).symm
  simp only [simulateQ_map, ← QueryImpl.simulateQ_compose, echo_dictionary, ← annotation_dictionary] at source ⊢
  exact source
#guard_full_output_values server includes [RegistrationNativeSecretWordServerRoot.client_source, annotation_dictionary, echo_dictionary]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.annotation_dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.annotation_dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.echo_dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.echo_dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.server
