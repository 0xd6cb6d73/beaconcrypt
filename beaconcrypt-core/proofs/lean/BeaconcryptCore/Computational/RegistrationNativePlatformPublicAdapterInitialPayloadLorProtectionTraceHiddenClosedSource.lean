-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosingSource
import BeaconcryptCore.Computational.RegistrationNativePlatformLorStatefulSupport
/-! Closing the complete corrected typed frontend retains every native source reply, hidden cache and World, with exact projection from the genuine symbolic provider. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource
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


local notation "backend" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler
  (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
local notation "nativeBackend" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual
  (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge
local notation "wordController" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks wire source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "nativeController" => RegistrationNativePlatformPublicFrontend.handler (n := n) setup checks wire source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
/-- Execute the literal original native typed frontend through its actual hidden callback and guarded World. -/
noncomputable def nativeTyped :=
  ((nativeBackend ∘ₛ RegistrationNativePlatformPublicCoinEmbedding.embed).mapStateTBase nativeController).flattenStateT
/-- Execute the symbolic-reference frontend through that same actual selective-hidden service. -/
noncomputable def wordTyped := RegistrationNativePlatformLorStatefulSupport.typed backend wordController
/-- Restore the exact native frontend references and actual hidden/World state. -/
def project (before : State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) :=
  (evaluate candidate before.1, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.native candidate before.2)
/-- One whole corrected typed callback has the same complete actual source outcome and projected state. -/
theorem query_source (query : TypedSpec.Domain)
    (before : State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) :
    Prod.map id (project source candidate) <$> (wordTyped setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge query).run before =
    (nativeTyped setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge query).run (project source candidate before) := by
  have compared := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback.handler (n := n)
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge query before.1
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source
    setup wire route sign seed scalar candidate selected pairs publicKey challenge
    (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((nativeController query).run (evaluate candidate before.1))) before.2
  have evaluated := congrArg (fun action =>
    (fun result => (result.1.1, (result.1.2,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.native candidate result.2))) <$>
      action.run before.2) compared
  have closed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2)))) projected
  simp only [wordTyped, nativeTyped, RegistrationNativePlatformLorStatefulSupport.typed_run,
    QueryImpl.flattenStateT_mapStateTBase_apply_run, project, StateT.run_map,
    QueryImpl.simulateQ_compose, Functor.map_map, Prod.map_def, id_eq] at evaluated closed ⊢
  exact evaluated.symm.trans closed
/-- Adaptive typed execution retains the whole actual native hidden state, not only its public event. -/
theorem program_source (work : OracleComp TypedSpec A)
    (before : State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK) :
    Prod.map id (project source candidate) <$> (simulateQ
      (wordTyped setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge) work).run before =
    (simulateQ (nativeTyped setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge) work).run (project source candidate before) := by
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (project source candidate)
    (query_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer candidate seed scalar route selected pairs publicKey challenge) work before
#guard_full_output_values nativeTyped includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual, RegistrationNativePlatformPublicFrontend.handler]
#guard_full_output_values wordTyped includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler, RegistrationNativePlatformSecretWordFrontend.handler]
#guard_full_output_values project includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.native, RegistrationNativePlatformSecretWordOrdinary.evaluate]
#guard_full_output_values query_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenFrontendCallback.handler, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.program_source]
#guard_full_output_values program_source includes [query_source]
#guard_full_output_values nativeTyped excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values wordTyped excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values project excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values query_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values program_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.wordTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.wordTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.program_source
