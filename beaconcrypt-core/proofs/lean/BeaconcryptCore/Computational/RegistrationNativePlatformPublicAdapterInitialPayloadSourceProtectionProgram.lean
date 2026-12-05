-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionInput
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionCollect
/-! A source DH specialization retains the original callback effects and replaces only a reply already fixed by its actual source implementation. The resulting free collector exposes the exact selected first coordinate before root admission; all other callback replies and failure branches remain arbitrary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram
open RegistrationAgreementExecutor (Spec)
open PqxdhRootTableInitialization (rootArray)
variable {S J A : Type} {other : OracleSpec J}

def force (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed) :
    QueryImpl Spec (OracleComp Spec)
  | .dh request => match request.secret_role with
      | .LocalIdentity => do
          let _ ← (Spec.query (.dh request) : OracleComp Spec _)
          pure (RegistrationAgreementRoot.nativeOption
            ((joint.staticDh seed (PqxdhPhase2GapDhSource.peer request.public_key)).map rootArray))
      | _ => (Spec.query (.dh request) : OracleComp Spec _)
  | query => (Spec.query query : OracleComp Spec _)

def Fixed (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (implementation : QueryImpl Spec (StateT S (OracleComp other))) : Prop :=
  ∀ peer before result, result ∈ support ((implementation (.dh ⟨.LocalIdentity, peer⟩)).run before) →
    result.1 = RegistrationAgreementRoot.nativeOption
      ((joint.staticDh seed (PqxdhPhase2GapDhSource.peer peer)).map rootArray)

/-- Replacing the fixed source reply retains the actual DH call and every one of its source state effects. -/
theorem query_source (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (implementation : QueryImpl Spec (StateT S (OracleComp other))) (fixed : Fixed joint seed implementation)
    (query : Spec.Domain) : simulateQ implementation (force joint seed query) = implementation query := by
  cases query with
  | dh request =>
    cases role : request.secret_role
    case LocalIdentity =>
      funext before
      change (simulateQ implementation (force joint seed (.dh request))).run before = (implementation (.dh request)).run before
      simp only [force, role, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      conv_rhs => rw [← bind_pure ((implementation (.dh request)).run before)]
      apply bind_congr_of_forall_mem_support
      intro result supported
      have source := fixed request.public_key before result (by cases request; cases role; exact supported)
      exact congrArg pure (Prod.ext source.symm rfl)
    all_goals simp only [force, role, simulateQ_spec_query]
  | _ => simp only [force, simulateQ_spec_query]

/-- The full adaptive source program retains every callback, reply and state effect under the local fixed-DH specialization. -/
theorem program_source (joint : PqxdhJointIdentity.Primitives) (seed : PqxdhJointIdentity.IdentitySeed)
    (implementation : QueryImpl Spec (StateT S (OracleComp other))) (fixed : Fixed joint seed implementation)
    (work : OracleComp Spec A) : simulateQ implementation (simulateQ (force joint seed) work) = simulateQ implementation work := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  exact query_source joint seed implementation fixed query

/-- Every supported successful specialized free collector contains the actual available selected first word. The raw DH query is still executed; its source-fixed reply is the only specialized value. -/
theorem collected_first (joint : PqxdhJointIdentity.Primitives) (dh : PqxdhJointGapDh.DhInterface joint)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (verified : PqxdhServerRootPreparation.Verified registration.InitPacket)
    (input : PqxdhServerRootPreparation.Inputs registration.InitPacket Unit PqxdhBeaconPhase2Preparation.Word32)
    (supported : some input ∈ support (simulateQ (force joint seed)
      (simulateQ RegistrationAgreementRoot.callbacks (PqxdhServerRootPreparation.collectVerified verified))))
    (selected : verified.keys.prekey = dh.publicKey scalar) :
    joint.staticDh seed (dh.publicKey scalar) = some (PqxdhPhase2InputBytes.word input.first) := by
  let implementation := (force joint seed).liftTarget (StateT Unit (OracleComp Spec))
  have lifted : (some input, ()) ∈ support ((simulateQ implementation
      (simulateQ RegistrationAgreementRoot.callbacks (PqxdhServerRootPreparation.collectVerified verified))).run ()) := by
    simpa only [implementation, simulateQ_liftTarget, OracleComp.liftM_run_StateT, bind_pure_comp, support_map] using
      Set.mem_image_of_mem (fun value => (value, ())) supported
  obtain ⟨_generated, _kem, _converted, identityState, firstState, _second, _third,
    _generatedCall, _kemCall, _convertedCall, _identityCall, firstCall, _secondCall, _thirdCall, _fourthCall⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionCollect.collect implementation verified input () () lifted
  have peer : PqxdhPhase2GapDhSource.peer (rootArray verified.keys.prekey) = verified.keys.prekey :=
    PqxdhPhase2InputBytes.word_rootArray _
  change (.Some input.first, firstState) ∈ support
    ((fun _ => (RegistrationAgreementRoot.nativeOption
      ((joint.staticDh seed (PqxdhPhase2GapDhSource.peer (rootArray verified.keys.prekey))).map rootArray), identityState)) <$>
      (Spec.query (.dh ⟨.LocalIdentity, rootArray verified.keys.prekey⟩) : OracleComp Spec _)) at firstCall
  rw [support_map] at firstCall
  obtain ⟨_reply, _called, same⟩ := firstCall
  have first := congrArg Prod.fst same
  rw [peer, selected] at first
  cases actual : joint.staticDh seed (dh.publicKey scalar) with
  | none => simp only [actual, Option.map_none, RegistrationAgreementRoot.nativeOption] at first; cases first
  | some value =>
    simp only [actual, Option.map_some, RegistrationAgreementRoot.nativeOption] at first
    have equal : rootArray value = input.first := by injection first
    rw [← equal, PqxdhPhase2InputBytes.word_rootArray]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.collected_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionProgram.collected_first
