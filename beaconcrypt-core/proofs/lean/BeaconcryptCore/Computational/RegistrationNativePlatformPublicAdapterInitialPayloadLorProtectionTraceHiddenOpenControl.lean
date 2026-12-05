-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift
/-! The actual hidden Server accept retains repeated pin authentication, replay rejection, effectful platform reservation and the same one-use prepared capability. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationServerReferenceCompiler (Environment)
open RegistrationNativeSecretWordMessage (ServerState)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (marked : Bool)
local notation "wordImpl" => (fun query => (StateT.lift ((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordInterface.liftLocal marked) query) : StateT P (StateT (State n KemSK) ProbComp) _))
local notation "nativeImpl" => (fun query => (StateT.lift (((handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked) query) : StateT P (StateT (State n KemSK) ProbComp) _))
/-- Every authentication hash, administrative and random request uses the same actual hidden/World effect and surrounding platform. -/
theorem effects_source :
    RegistrationNativePlatformServerOpenControl.effects nativeImpl =
      RegistrationNativePlatformSecretWordOpen.effects wordImpl := by
  funext query
  simp only [RegistrationNativePlatformServerOpenControl.effects, RegistrationNativePlatformSecretWordOpen.effects,
    QueryImpl.apply_compose, RegistrationBeaconReferenceCompiler.effect, RegistrationNativeSecretWordInterface.effect,
    RegistrationNativePublicFrontend.liftLocal, RegistrationNativeSecretWordInterface.liftLocal,
    RegistrationNativeSecretWordCheckedFrontend.realization, simulateQ_spec_query]
attribute [local irreducible] RegistrationNativePlatformServerOpenKernel.agreement
  RegistrationNativePlatformSecretWordOpen.agreement
/-- Replay rejection and the actual effectful reservation precede the same hidden agreement and one-use retention on every branch. -/
theorem after_authentication (checks : Checks)
    (reserve : StateT P (StateT (State n KemSK) ProbComp) Bool) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (before : ServerState) (env : Environment) :
    (((RegistrationNativePlatformServerOpenControl.afterAuthentication nativeImpl reserve setup checks packet authenticated).run
      (before.eval candidate)).run env) =
      (fun result => ((result.1.1, result.1.2.eval candidate), result.2)) <$>
        (((RegistrationNativePlatformSecretWordOpen.afterAuthentication wordImpl reserve setup checks packet authenticated).run before).run env) := by
  simp only [RegistrationNativePlatformServerOpenControl.afterAuthentication, RegistrationNativePlatformSecretWordOpen.afterAuthentication,
    StateT.run_bind, StateT.run_get, pure_bind]
  simp only [show (before.eval candidate).consumed = before.consumed from rfl]
  by_cases replayed : before.consumed.contains (RegistrationReplaySchedule.identifier authenticated) = true
  · simp only [replayed, ite_true, StateT.run_pure, LawfulApplicative.map_pure]
  · simp only [replayed, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_lift,
      bind_pure_comp, map_bind, bind_map_left]
    refine bind_congr (fun admitted => ?_)
    cases admitted with
    | false => simp only [Bool.false_eq_true, ite_false, StateT.run_pure, LawfulApplicative.map_pure]
    | true =>
      simp only [ite_true, StateT.run_bind, map_bind]
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift.agreement
        setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks packet authenticated before env, bind_map_left]
      refine bind_congr (fun reached => ?_)
      cases accepted : reached.1.1 with
      | fail error | div =>
        simp only [RegistrationNativeSecretWordServerRoot.restore, StateT.run_pure, LawfulApplicative.map_pure]
      | ok selectedReady =>
        cases selectedReady with
        | none => simp only [RegistrationNativeSecretWordServerRoot.restore, Option.map_none,
            StateT.run_pure, LawfulApplicative.map_pure]
        | some ready =>
          simp only [RegistrationNativeSecretWordServerRoot.restore, Option.map_some,
            RegistrationNativePlatformServerReferenceAccept.retain, RegistrationNativePlatformSecretWordOpen.retain, StateT.run]
          have kept := RegistrationNativeSecretWordCheckedServerAccept.retain candidate ready reached.1.2
          cases actual : RegistrationNativeSecretWordServerMaterial.retain ready reached.1.2 <;>
            simp only [actual, RegistrationNativeSecretWordCheckedServerAccept.retained] at kept
          all_goals rw [← kept]
          all_goals simp only [StateT.monad_pure_def, StateT.pure]
          all_goals exact (LawfulApplicative.map_pure (f := StateT P (StateT (State n KemSK) ProbComp)) _ _).symm
#guard_full_output_values after_authentication includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift.agreement, RegistrationNativeSecretWordCheckedServerAccept.retain]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.effects_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.after_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenControl.after_authentication
