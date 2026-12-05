-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSelectiveHiddenInterpreter
import BeaconcryptCore.Computational.RegistrationNativeSecretWordKemEarly
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceKem
import BeaconcryptCore.Computational.CborRecordWorldSimulation
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! This concrete Word backend invokes the actual selective-hidden material service, its private cache and guarded World, retaining hidden references and absent replies. The genuine symbolic early-KEM pool supplies evaluated native pool/phase fields. Its prepare, routed and nonrouted leaves derive the accepted-token KEM contract internally. Full frontend/native execution correspondence is a separate remaining theorem, not asserted by this definition or contract. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open PqxdhKemIndCca
variable {n : Nat} {I KemSK A : Type} {base : OracleSpec I}
/-- The actual hidden-service frame, source World and genuine symbolic KEM pool/phase. -/
structure State (n : Nat) (KemSK : Type) where
  frame : RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase
  kem : RegistrationNativeSecretWordKemProvider.State KemSK
  world : PqxdhRecordLiftWorld.State n
/-- Restore only the actual KEM pool and phase from the genuine Word provider's exact evaluation. -/
def native (candidate : MlKemSharedSecret) (before : State n KemSK) :
    RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n :=
  (({ before.frame.1 with pool := (RegistrationNativeSecretWordKemProvider.evalState candidate before.kem).1, provider := (RegistrationNativeSecretWordKemProvider.evalState candidate before.kem).2 }, before.frame.2), before.world)
/-- Execute the actual native hidden callback with its complete reached material/cache/World state. -/
noncomputable def onNative (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (candidate : MlKemSharedSecret)
    (work : StateT (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
      (OracleComp (PqxdhRecordLiftInterface.WorldSpec n)) A) : StateT (State n KemSK) ProbComp A := fun before =>
  (fun result => (result.1.1, { before with frame := result.1.2, world := result.2 })) <$>
    (simulateQ (CborRecordWorldSimulation.guarded setup (RegistrationNativeWire.ledgerCodec wire) route)
      (work.run (native candidate before).1)).run before.world
/-- The genuine early Word provider follows the actual environment coin route, retaining both uniform and effect counters. -/
noncomputable def routed (setup : Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain) :
    StateT (State n KemSK) ProbComp ((RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query) := fun before =>
  (fun result => (result.1.1, { before with kem := result.1.2, world := result.2 })) <$>
    (simulateQ (fun coin => PqxdhRecordLiftWorld.effects (.inl coin))
      ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before.kem)).run before.world
/-- The complete Word dispatcher uses the actual hidden material service and every ordinary World continuation. -/
noncomputable def handler (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    QueryImpl (RegistrationNativeSecretWordInterface.Spec n KemSK) (StateT (State n KemSK) ProbComp)
  | .inl (.inl message) => Option.map (fun _ => message) <$>
      onNative setup wire route candidate
        (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
          (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message))))
  | .inl (.inr (.inl (.inl message))) => onNative setup wire route candidate
      (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
        (.inl (.inr (.inl (.inl (RegistrationNativeSecretWordMessage.eval candidate message))))))
  | .inl (.inr (.inl (.inr query))) => onNative setup wire route candidate
      (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate)
        (.inl (.inr (.inl (.inr query)))))
  | .inl (.inr (.inr query)) => routed setup selected pairs publicKey challenge query
  | .inr query => onNative setup wire route candidate
      (RegistrationNativeSelectiveHiddenInterpreter.handler setup wire sign seed scalar candidate
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected pairs publicKey challenge candidate) (.inr query))
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl
/-- Actual preparation echoes the same symbolic reference precisely when its evaluated native input exists and preserves the genuine KEM state. -/
theorem prepare_receipt (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (message : Message) (before : State n KemSK) (result : Option Message × State n KemSK)
    (supported : result ∈ support ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge
      (.inl (.inl message))).run before)) :
    result.1 = (RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar message).map (fun _ => message) ∧
      result.2.kem = before.kem := by
  dsimp only [handler] at supported
  rw [StateT.run_map] at supported
  simp only [onNative, StateT.run, RegistrationNativeSelectiveHiddenInterpreter.handler,
    RegistrationNativeSelectiveHiddenInterpreter.onBase, RegistrationNativeHiddenInterpreter.handler,
    RegistrationNativeHiddenInterpreter.onKeys, RegistrationNativeHiddenService.prepare,
    pure_apply, simulateQ_pure, map_pure, mem_support_pure_iff] at supported
  cases supported
  constructor
  · simp only [← RegistrationNativeSecretWordMessage.input_eval, Option.map_map, Function.comp_def]
  · rfl

/-- Non-KEM native callbacks update their actual hidden/World state while preserving the complete Word KEM pool and phase. -/
theorem onNative_kem (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (candidate : MlKemSharedSecret)
    (work : StateT (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase)
      (OracleComp (PqxdhRecordLiftInterface.WorldSpec n)) A)
    (before : State n KemSK) (result : A × State n KemSK)
    (supported : result ∈ support ((onNative setup wire route candidate work).run before)) :
    result.2.kem = before.kem := by
  simp only [onNative, StateT.run, support_map] at supported
  obtain ⟨reached, _actual, rfl⟩ := supported
  rfl

/-- All actual nonrouted leaves retain the same genuine Word provider state. -/
theorem quiet (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain)
    (ordinary : RegistrationNativePlatformLorSourceKem.NoRouted query)
    (before : State n KemSK) (result : (RegistrationNativeSecretWordInterface.Spec n KemSK).Range query × State n KemSK)
    (supported : result ∈ support ((handler setup wire route sign seed scalar candidate selected pairs publicKey challenge query).run before)) :
    result.2.kem = before.kem := by
  rcases query with (message | (message | common) | routed) | record
  · exact (prepare_receipt setup wire route sign seed scalar candidate selected pairs publicKey challenge message before result supported).2
  · exact onNative_kem setup wire route candidate _ before result supported
  · exact onNative_kem setup wire route candidate _ before result supported
  · cases ordinary
  · exact onNative_kem setup wire route candidate _ before result supported

private theorem counted_support (work : ProbComp A) (before : PqxdhRecordLiftWorld.State n)
    (result : A × PqxdhRecordLiftWorld.State n)
    (called : result ∈ support ((simulateQ (fun coin => PqxdhRecordLiftWorld.effects (.inl coin)) work).run before)) :
    result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset
    (fun coin => PqxdhRecordLiftWorld.effects (.inl coin)) work before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem Prod.fst called

/-- The World-counted routed callback has its actual genuine early-provider reply and reached pool/phase. -/
theorem routed_receipt (setup : Setup base KemSK) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : State n KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × State n KemSK)
    (supported : result ∈ support ((routed setup selected pairs publicKey challenge query).run before)) :
    (result.1, result.2.kem) ∈ support
      ((RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge query).run before.kem) := by
  simp only [routed, StateT.run, support_map] at supported
  obtain ⟨reached, called, rfl⟩ := supported
  exact counted_support _ before.world reached called

/-- The concrete hidden backend derives the accepted-token provenance contract from its actual prepare, provider and ordinary leaves. -/
theorem contract (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (candidate : MlKemSharedSecret)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) :
    RegistrationNativePlatformLorSourceKem.Contract
      (handler (n := n) setup wire route sign seed scalar candidate selected pairs publicKey challenge)
      (fun before => before.kem) (RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar)
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge) := by
  constructor
  · exact prepare_receipt setup wire route sign seed scalar candidate selected pairs publicKey challenge
  · exact routed_receipt setup selected pairs publicKey challenge
  · exact quiet setup wire route sign seed scalar candidate selected pairs publicKey challenge

#guard_full_output_values native includes [RegistrationNativeSecretWordKemProvider.evalState]
#guard_full_output_values onNative includes [CborRecordWorldSimulation.guarded, native]
#guard_full_output_values routed includes [RegistrationNativeSecretWordKemEarly.early, PqxdhRecordLiftWorld.effects]
#guard_full_output_values handler includes [RegistrationNativeSelectiveHiddenInterpreter.handler, RegistrationNativeSecretWordMessage.eval, onNative, routed]
#guard_full_output_values prepare_receipt includes [RegistrationNativeSecretWordMessage.input_eval]
#guard_full_output_values quiet includes [prepare_receipt, onNative_kem]
#guard_full_output_values routed_receipt includes [counted_support]
#guard_full_output_values contract includes [prepare_receipt, routed_receipt, quiet]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.onNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.onNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.routed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.routed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.prepare_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.prepare_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.onNative_kem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.onNative_kem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.routed_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.routed_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract
