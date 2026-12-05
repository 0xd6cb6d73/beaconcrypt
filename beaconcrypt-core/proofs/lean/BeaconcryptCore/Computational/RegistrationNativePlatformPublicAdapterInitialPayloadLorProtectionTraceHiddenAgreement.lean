-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram
import BeaconcryptCore.Computational.RegistrationNativeSecretWordCheckedFrontendLift
import BeaconcryptCore.Computational.RegistrationNativeSecretWordServerSource
/-! The actual native Server collector and ordered root preparation retain their complete environment and the same hidden backend through symbolic evaluation. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationServerReferenceCompiler (Environment)
open RegistrationNativeSecretWordMessage (ServerState)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (marked : Bool)
local notation "wordImpl" => handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordInterface.liftLocal marked
local notation "nativeImpl" => (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked
/-- Literal native local realization follows the same selected getter route as the symbolic local frontend. -/
theorem local_dictionary : nativeImpl = wordImpl ∘ₛ RegistrationNativeSecretWordServerSource.realize candidate := by
  funext query
  have localSource := congrArg (fun implementation => simulateQ
    (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge) (implementation query))
    (RegistrationNativeSecretWordCheckedFrontendLift.realization_local candidate marked)
  simpa only [QueryImpl.apply_compose, QueryImpl.simulateQ_compose] using localSource
/-- The exact original ordered collector preserves every reached environment and hidden backend under symbolic evaluation. -/
theorem collect (checks : Checks) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (before : Environment) :
    simulateQ nativeImpl ((RegistrationNativeKemReferenceCompiler.collect setup checks packet authenticated).run before) =
      Prod.map (Option.map (RegistrationNativeSecretWordServerCollect.eval candidate)) id <$>
        simulateQ wordImpl ((RegistrationNativeSecretWordServerCompiler.collect setup checks packet authenticated).run before) := by
  rw [local_dictionary, QueryImpl.simulateQ_compose, RegistrationNativeSecretWordServerSource.collector_source, simulateQ_map]
attribute [local irreducible] RegistrationNativeKemReferenceCompiler.collect
  RegistrationNativeSecretWordServerCompiler.collect RegistrationServerReferenceRoot.client
  RegistrationNativeSecretWordServerRoot.client
/-- Actual ordered agreement keeps the complete optional prepared token and environment, with the actual hidden backend and no demand. -/
theorem agreement (checks : Checks) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (before : ServerState) (env : Environment) :
    simulateQ nativeImpl
      (((RegistrationServerOpenReferenceCompiler.agreement setup checks packet authenticated).run (before.eval candidate)).run env) =
      (fun result => ((RegistrationNativeSecretWordServerRoot.restore candidate result.1.1, result.1.2.eval candidate), result.2)) <$>
        simulateQ wordImpl
          (((RegistrationNativeSecretWordServerCompiler.agreement setup checks packet authenticated).run before).run env) := by
  simp only [RegistrationServerOpenReferenceCompiler.agreement, RegistrationNativeSecretWordServerCompiler.agreement,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind, map_bind]
  rw [collect setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks packet authenticated env, bind_map_left]
  simp only [simulateQ_pure, bind_pure_comp, bind_map_left]
  apply bind_congr
  intro reached
  cases chosen : reached.1 with
  | none =>
      simp only [Prod.map, chosen, Option.map_none, StateT.run_pure, simulateQ_pure, map_pure,
        RegistrationNativeSecretWordServerRoot.restore]
      rfl
  | some collected =>
      simp only [Prod.map, chosen, Option.map_some, StateT.run_map, StateT.run_lift, bind_pure_comp, simulateQ_map, Functor.map_map]
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.server
        setup wire route sign seed scalar candidate selected pairs publicKey challenge marked authenticated.binding collected]
      simp only [Functor.map_map, id_eq]
#guard_full_output_values local_dictionary includes [RegistrationNativeSecretWordCheckedFrontendLift.realization_local]
#guard_full_output_values collect includes [local_dictionary, RegistrationNativeSecretWordServerSource.collector_source]
#guard_full_output_values agreement includes [collect, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenPreparationProgram.server]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.local_dictionary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.local_dictionary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.collect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.collect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.agreement
