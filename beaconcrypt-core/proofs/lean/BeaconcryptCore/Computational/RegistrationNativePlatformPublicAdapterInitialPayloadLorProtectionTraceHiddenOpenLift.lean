-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordOpen
/-! Actual hidden agreement lifts through the common persistent platform state; the later accept reservation may mutate that same platform. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend (State handler)
open RegistrationServerReferenceCompiler (Environment)
open RegistrationNativeSecretWordMessage (ServerState)
variable {n : Nat} {I KemSK P A : Type} {base : OracleSpec I}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem lift_program {J : Type} {spec : OracleSpec J} {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl spec m) (work : OracleComp spec A) :
    simulateQ (fun query => (StateT.lift (implementation query) : StateT P m _)) work =
      StateT.lift (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
    funext previous
    simp only [simulateQ_pure, StateT.monad_pure_def, StateT.pure, StateT.lift, pure_bind]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    funext previous
    simp only [StateT.monad_bind_def, StateT.bind, StateT.lift, bind_assoc, pure_bind]
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (marked : Bool)
local notation "wordImpl" => handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordInterface.liftLocal marked
local notation "nativeImpl" => (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge ∘ₛ RegistrationNativeSecretWordCheckedFrontend.realization candidate) ∘ₛ RegistrationNativePublicFrontend.liftLocal marked
/-- The exact native and symbolic agreement share the same unchanged surrounding platform and actual adaptive hidden backend. -/
theorem agreement (checks : Checks) (packet : registration.InitPacket)
    (authenticated : registration.AuthenticatedInit) (before : ServerState) (env : Environment) :
    (((RegistrationNativePlatformServerOpenKernel.agreement
      (fun query => (StateT.lift (nativeImpl query) : StateT P (StateT (State n KemSK) ProbComp) _))
      setup checks packet authenticated).run (before.eval candidate)).run env) =
      (fun result => ((RegistrationNativeSecretWordServerRoot.restore candidate result.1.1, result.1.2.eval candidate), result.2)) <$>
        (((RegistrationNativePlatformSecretWordOpen.agreement
          (fun query => (StateT.lift (wordImpl query) : StateT P (StateT (State n KemSK) ProbComp) _))
          setup checks packet authenticated).run before).run env) := by
  change simulateQ (fun query => (StateT.lift (nativeImpl query) : StateT P (StateT (State n KemSK) ProbComp) _))
    (((RegistrationServerOpenReferenceCompiler.agreement setup checks packet authenticated).run (before.eval candidate)).run env) = _
  simp only [RegistrationNativePlatformSecretWordOpen.agreement, StateT.run, lift_program]
  have low := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.agreement (n := n)
    setup wire route sign seed scalar candidate selected pairs publicKey challenge marked checks packet authenticated before env
  dsimp only [StateT.run] at low
  rw [low]
  funext previous
  simp only [map_apply, StateT.lift, bind_pure_comp, Functor.map_map]
  rfl
#guard_full_output_values agreement includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenAgreement.agreement, lift_program]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenOpenLift.agreement
