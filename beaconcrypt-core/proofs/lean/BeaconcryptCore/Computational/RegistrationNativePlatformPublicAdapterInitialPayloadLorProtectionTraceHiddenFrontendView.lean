-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpen
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontendView
/-! Native local and symbolic callback bases close through the same actual hidden backend and preserve their common persistent platform state. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView
open PqxdhServerAuthExperiment (Setup)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
variable {n : Nat} {I KemSK Platform A : Type} {base : OracleSpec I}
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
/-- Interpret the actual local native base through its external-coin embedding and literal hidden realization. -/
noncomputable def nativeBase (work : RegistrationNativePlatformPublicFrontend.Base n KemSK Platform A) :
    StateT Platform (StateT (State n KemSK) ProbComp) A :=
  RegistrationNativePlatformInterpret.state
    ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ
      (RegistrationNativePlatformPublicCoinEmbedding.embed ∘ₛ RegistrationNativePlatformPublicFrontend.embedLocal)) work
/-- Interpret the actual symbolic local base through the same complete hidden service and World. -/
noncomputable def wordBase (work : StateT Platform (OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK)) A) :
    StateT Platform (StateT (State n KemSK) ProbComp) A :=
  RegistrationNativePlatformInterpret.state (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge) work
/-- The exact native base interpretation preserves pure and bind in the actual shared platform/backend. -/
theorem native_hom : Cslib.IsMonadHom (RegistrationNativePlatformPublicFrontend.Base n KemSK Platform)
    (StateT Platform (StateT (State n KemSK) ProbComp))
    (nativeBase setup wire route sign seed scalar candidate selected pairs publicKey challenge) :=
  RegistrationNativePlatformBuildInterpret.state_hom _
/-- The exact symbolic base interpretation preserves pure and bind in that same shared platform/backend. -/
theorem word_hom : Cslib.IsMonadHom (StateT Platform (OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK)))
    (StateT Platform (StateT (State n KemSK) ProbComp))
    (wordBase setup wire route sign seed scalar candidate selected pairs publicKey challenge) :=
  RegistrationNativePlatformBuildInterpret.state_hom _
/-- Every actual indexed local native callback follows its original selected getter routing and retains the complete platform. -/
theorem native_local (marked : Bool) (query : (RegistrationBeaconReferenceCompiler.Spec n KemSK).Domain) :
    nativeBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativePlatformPublicFrontend.localHandler marked query) =
    (StateT.lift ((((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked) query)) :
      StateT Platform (StateT (State n KemSK) ProbComp) _) := by
  funext previous
  simp only [nativeBase, RegistrationNativePlatformInterpret.state, RegistrationNativePlatformPublicFrontend.localHandler,
    StateT.run_lift, lift_apply, bind_pure_comp, simulateQ_map, QueryImpl.apply_compose]
  congr 1
  have embedded := congrArg (simulateQ (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
    RegistrationNativeSecretWordCheckedFrontend.realization candidate))
    (congrFun (RegistrationNativePlatformSecretWordFrontendView.local_embedding marked) query)
  simpa only [QueryImpl.apply_compose, QueryImpl.simulateQ_compose] using embedded
/-- Every actual symbolic local leaf follows that same shared hidden backend and retains the complete platform. -/
theorem word_local (marked : Bool) (query : (RegistrationNativeSecretWordInterface.LocalSpec n KemSK).Domain) :
    wordBase setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativePlatformSecretWordFrontendView.wordLocal marked query) =
    (StateT.lift (((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ
      RegistrationNativeSecretWordInterface.liftLocal marked) query)) : StateT Platform (StateT (State n KemSK) ProbComp) _) := by
  funext previous
  simp only [wordBase, RegistrationNativePlatformInterpret.state, RegistrationNativePlatformSecretWordFrontendView.wordLocal,
    StateT.run_lift, lift_apply, bind_pure_comp, simulateQ_map, QueryImpl.apply_compose]
/-- The actual effectful platform sampler follows the same World coin route and keeps its full mutable platform poststate. -/
theorem platform (work : StateT Platform ProbComp A) :
    nativeBase (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativePlatformPublicFrontend.platform work) =
    wordBase (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (RegistrationNativePlatformSecretWordOrdinary.platform work) := by
  funext previous
  simp only [nativeBase, wordBase, RegistrationNativePlatformInterpret.state,
    RegistrationNativePlatformPublicFrontend.platform, RegistrationNativePlatformSecretWordOrdinary.platform,
    StateT.run, ← QueryImpl.simulateQ_compose]
  apply congrArg (fun implementation => simulateQ implementation (work.run previous))
  funext coin
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicFrontend.localCoin,
    RegistrationNativePlatformPublicFrontend.embedLocal, RegistrationNativePlatformPublicFrontend.publicCoin,
    RegistrationNativePlatformPublicCoinEmbedding.embed, simulateQ_spec_query]
  rfl
#guard_full_output_values nativeBase includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler, RegistrationNativeSecretWordCheckedFrontend.realization, RegistrationNativePlatformPublicCoinEmbedding.embed, RegistrationNativePlatformPublicFrontend.embedLocal]
#guard_full_output_values wordBase includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler]
#guard_full_output_values native_hom includes [RegistrationNativePlatformBuildInterpret.state_hom]
#guard_full_output_values word_hom includes [RegistrationNativePlatformBuildInterpret.state_hom]
#guard_full_output_values native_local includes [RegistrationNativePlatformSecretWordFrontendView.local_embedding]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.nativeBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.nativeBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.wordBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.wordBase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.native_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.native_hom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.word_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.word_hom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.native_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.native_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.word_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.word_local

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.platform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView.platform
