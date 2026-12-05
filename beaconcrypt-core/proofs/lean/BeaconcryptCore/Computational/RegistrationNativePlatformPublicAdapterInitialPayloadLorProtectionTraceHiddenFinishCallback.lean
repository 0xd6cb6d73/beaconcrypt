-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms
/-! The corrected whole finish callback joins its exact local Word source equation to the actual global envelope. The original opaque owner roster, scalar route, complete environment and persistent platform state are retained. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (handler)
open PqxdhKemIndCca
open RegistrationNativePlatformSecretWordOrdinary (State evaluate)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendView (nativeBase)
variable {n : Nat} {I KemSK Platform : Type} {base : OracleSpec I}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) : (StateT.lift work : StateT S m X) before =
      (fun value => (value, before)) <$> work := bind_pure_comp _ _

theorem finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : State source Platform) :
    simulateQ ((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate))
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        ((RegistrationNativePlatformPublicFrontend.executeLocal (RegistrationNativePlatformPublicFrontend.beacon
          (RegistrationNativePlatformPublicFrontend.finish setup wire source index packet))).run (evaluate candidate before))) =
      Prod.map id (evaluate candidate) <$>
        simulateQ (handler setup wire route sign seed scalar candidate selected pairs publicKey challenge)
          ((RegistrationNativePlatformSecretWordFrontend.finish setup wire source index packet).run before) := by
  simp only [RegistrationNativePlatformPublicFrontend.executeLocal, RegistrationNativePlatformPublicFrontend.beacon,
    RegistrationNativePlatformPublicFrontend.finish, RegistrationNativePlatformSecretWordFrontend.finish,
    evaluate, Prod.map_def, id_eq, RegistrationNativeSecretWordMessage.State.eval, StateT.run]
  cases found : before.1.beacons[index]? with
  | none =>
    simp only [StateT.monad_pure_def, StateT.pure, simulateQ_pure]
    simp only [LawfulApplicative.map_pure, simulateQ_pure]
    exact (LawfulApplicative.map_pure (f := StateT (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) ProbComp) _ _).symm
  | some owner =>
    let nativeWork := match owner.scalar with
      | none => ((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup wire source packet).run owner.view).run before.1.environment
      | some localScalar => simulateQ (RegistrationNativePublicOwners.ordinary setup localScalar)
          (((RegistrationNativePlatformBeaconReferenceFinish.finish (n := n) setup wire source packet).run owner.view).run before.1.environment)
    let wordWork := match owner.scalar with
      | none => ((RegistrationNativePlatformSecretWordFinish.finish (n := n) setup wire source packet).run owner.view).run before.1.environment
      | some localScalar => simulateQ (RegistrationNativeSecretWordOwners.ordinary setup localScalar)
          (((RegistrationNativePlatformSecretWordFinish.finish (n := n) setup wire source packet).run owner.view).run before.1.environment)
    have same : simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl (n := n)
        setup wire route sign seed scalar candidate selected pairs publicKey challenge none) nativeWork =
        simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl
          setup wire route sign seed scalar candidate selected pairs publicKey challenge none) wordWork := by
      have sourceEq := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.finish_source (n := n)
        setup wire route sign seed scalar candidate selected pairs publicKey challenge owner.scalar source packet owner.view before.1.environment
      cases ownScalar : owner.scalar with
      | none =>
        simpa only [nativeWork, wordWork, ownScalar,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl] using sourceEq
      | some localScalar =>
        simpa only [nativeWork, wordWork, ownScalar,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl,
          QueryImpl.simulateQ_compose] using sourceEq
    have nativeMap := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.native_program (Platform := Platform)
      setup wire route sign seed scalar candidate selected pairs publicKey challenge false nativeWork
    dsimp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.nativeImpl,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenLocalPreparation.wordImpl] at same
    rw [same] at nativeMap
    have compared := congrArg (fun action => action.run before.2) nativeMap
    have lifted := congrArg (fun action => (fun result => (result.1.1.1,
      (({ server := before.1.server.eval candidate,
          beacons := before.1.beacons.set index { owner with view := result.1.1.2 },
          environment := result.1.2, parsedAccepts := before.1.parsedAccepts } : RegistrationNativePublicFrontend.State source), result.2))) <$> action) compared
    simp only [nativeBase, RegistrationNativePlatformInterpret.state, QueryImpl.simulateQ_compose,
      StateT.run, map_apply, lift_apply, simulateQ_map, Functor.map_map, Prod.map_def, id_eq,
      nativeWork, wordWork] at lifted ⊢
    convert lifted using 1

#guard_full_output_values finish includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinish.finish_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendPrograms.native_program]
#guard_full_output_values finish excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFinishCallback.finish
