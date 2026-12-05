-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource
/-! The complete actual Beacon collector and root client retain the optional owner-local translation, full environment and adaptive hidden backend through Word evaluation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation (nativeImpl wordImpl)
open RegistrationBeaconReferenceCompiler (SelectedOwner)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {I KemSK Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (localScalar : Option PqxdhJointGapDh.ScalarBytes)
/-- The original indexed Beacon collector keeps every reached environment and provider outcome in the actual hidden source. -/
theorem collect (owner : SelectedOwner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (before : EnvState Auxiliary) :
    simulateQ (nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
      ((RegistrationBeaconReferenceCompiler.collect setup owner oneTime authenticated).run before) =
      Prod.map (Option.map (RegistrationNativeSecretWordBeaconPrepare.eval candidate)) id <$>
        simulateQ (wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
          ((RegistrationNativeSecretWordBeaconCompiler.collect setup owner oneTime authenticated).run before) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.local_dictionary,
    QueryImpl.simulateQ_compose, RegistrationNativeSecretWordBeaconSource.collector_source, simulateQ_map]
attribute [local irreducible] RegistrationBeaconReferenceCompiler.collect
  RegistrationNativeSecretWordBeaconCompiler.collect RegistrationBeaconReferenceRoot.client
  RegistrationNativeSecretWordBeaconRoot.client
/-- Actual Beacon agreement keeps its optional prepared capability and entire reached environment on the same hidden backend, including ordinary-owner DH refusals. -/
theorem agreement (owner : SelectedOwner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (before : EnvState Auxiliary) :
    simulateQ (nativeImpl (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
      ((RegistrationBeaconReferenceCompiler.agreement setup owner oneTime authenticated).run before) =
      Prod.map (RegistrationNativeSecretWordBeaconRoot.restore candidate) id <$>
        simulateQ (wordImpl setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar)
          ((RegistrationNativeSecretWordBeaconCompiler.agreement setup owner oneTime authenticated).run before) := by
  simp only [RegistrationBeaconReferenceCompiler.agreement, RegistrationNativeSecretWordBeaconCompiler.agreement,
    StateT.run_bind, simulateQ_bind, map_bind]
  rw [collect setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar owner oneTime authenticated before, bind_map_left]
  refine bind_congr (fun reached => ?_)
  cases chosen : reached.1 with
  | none => simp only [Prod.map, chosen, Option.map_none, StateT.run_pure, simulateQ_pure,
      LawfulApplicative.map_pure, RegistrationNativeSecretWordBeaconRoot.restore]
  | some pending =>
      simp only [Prod.map, chosen, Option.map_some, StateT.run_lift, bind_pure_comp, simulateQ_map, Functor.map_map]
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.beacon
        setup wire route sign seed scalar candidate selected pairs publicKey challenge localScalar authenticated pending]
      simp only [Functor.map_map]
#guard_full_output_values collect includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.local_dictionary, RegistrationNativeSecretWordBeaconSource.collector_source]
#guard_full_output_values agreement includes [collect, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalSource.beacon]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.collect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.collect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBeaconAgreement.agreement
