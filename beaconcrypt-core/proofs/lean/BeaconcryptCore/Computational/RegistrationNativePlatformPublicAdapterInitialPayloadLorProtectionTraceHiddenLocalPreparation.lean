-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedOrdinary
/-! The actual hidden preparation retains the ordinary owner's exact optional local-DH translation and the same opaque KEM word; the checked material interpreter is not used. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
/-- The actual literal native local callback, with the optional owner's genuine local-DH translation. -/
noncomputable def nativeImpl (localScalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationBeaconReferenceCompiler.Spec n KemSK) (StateT (State n KemSK) ProbComp) :=
  let direct := (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
    RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal false
  match localScalar with
  | none => direct
  | some localScalar => direct ∘ₛ RegistrationNativePublicOwners.ordinary setup localScalar
/-- The same actual symbolic callback retains ordinary-owner materialization before its hidden preparation. -/
noncomputable def wordImpl (localScalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativeSecretWordInterface.LocalSpec n KemSK) (StateT (State n KemSK) ProbComp) :=
  let direct := handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
    RegistrationNativeSecretWordInterface.liftLocal false
  match localScalar with
  | none => direct
  | some localScalar => direct ∘ₛ RegistrationNativeSecretWordOwners.ordinary setup localScalar
/-- Direct preparation evaluates only the queried reference and retains the same actual hidden backend. -/
theorem direct_preparation (message : RegistrationNativeSecretWordMessage.Message) :
    simulateQ (nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge none)
      (RegistrationBeaconReferenceCompiler.prepare (RegistrationNativeSecretWordMessage.eval candidate message)) =
    Option.map (RegistrationNativeSecretWordMessage.eval candidate) <$>
      simulateQ (wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge none)
        (RegistrationNativeSecretWordInterface.prepare message) := by
  funext before
  simp only [nativeImpl, wordImpl, QueryImpl.apply_compose, RegistrationBeaconReferenceCompiler.prepare,
    RegistrationNativeSecretWordInterface.prepare, RegistrationNativeSecretWordCheckedFrontend.realization,
    RegistrationNativePublicFrontend.liftLocal, RegistrationNativeSecretWordInterface.liftLocal,
    simulateQ_map, simulateQ_spec_query, handler, Functor.map_map, Option.map_map, Function.comp_def]
  rfl
/-- Optional ordinary-owner materialization preserves its exact refused or supplied preparation reply, opaque word and reached hidden state. -/
theorem preparation_source (localScalar : Option PqxdhJointGapDh.ScalarBytes)
    (message : RegistrationNativeSecretWordMessage.Message) :
    simulateQ (nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
      (RegistrationBeaconReferenceCompiler.prepare (RegistrationNativeSecretWordMessage.eval candidate message)) =
    Option.map (RegistrationNativeSecretWordMessage.eval candidate) <$>
      simulateQ (wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
        (RegistrationNativeSecretWordInterface.prepare message) := by
  cases localScalar with
  | none => exact direct_preparation setup wire route sign seed scalar candidate selected pairs publicKey challenge message
  | some localScalar =>
    have translated := RegistrationNativeSecretWordLocalMessage.eval_materialize setup.joint setup.dh localScalar candidate message
    cases formed : RegistrationNativeSecretWordLocalMessage.materialize setup.joint setup.dh localScalar message with
    | none =>
      have old : RegistrationNativeLocalMessage.materialize setup.joint setup.dh localScalar (RegistrationNativeSecretWordMessage.eval candidate message) = none := by
        simpa only [formed, Option.map_none] using translated.symm
      simp only [nativeImpl, wordImpl, QueryImpl.apply_compose, RegistrationBeaconReferenceCompiler.prepare,
        RegistrationNativeSecretWordInterface.prepare, simulateQ_spec_query, RegistrationNativePublicOwners.ordinary,
        RegistrationNativeSecretWordOwners.ordinary, old, formed, simulateQ_pure, LawfulApplicative.map_pure, Option.map_none]
    | some supplied =>
      have old : RegistrationNativeLocalMessage.materialize setup.joint setup.dh localScalar (RegistrationNativeSecretWordMessage.eval candidate message) =
          some (RegistrationNativeSecretWordMessage.eval candidate supplied) := by
        simpa only [formed, Option.map_some] using translated.symm
      simp only [nativeImpl, wordImpl, QueryImpl.apply_compose, RegistrationBeaconReferenceCompiler.prepare,
        RegistrationNativeSecretWordInterface.prepare, simulateQ_spec_query, RegistrationNativePublicOwners.ordinary,
        RegistrationNativeSecretWordOwners.ordinary, old, formed]
      simpa only [nativeImpl, wordImpl, RegistrationBeaconReferenceCompiler.prepare,
        RegistrationNativeSecretWordInterface.prepare, simulateQ_spec_query, QueryImpl.apply_compose] using
        direct_preparation (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge supplied
#guard_full_output_values nativeImpl includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler, RegistrationNativeSecretWordCheckedFrontend.realization, RegistrationNativePublicOwners.ordinary]
#guard_full_output_values wordImpl includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler, RegistrationNativeSecretWordOwners.ordinary]
#guard_full_output_values preparation_source includes [direct_preparation, RegistrationNativeSecretWordLocalMessage.eval_materialize]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.direct_preparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.direct_preparation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.preparation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.preparation_source
