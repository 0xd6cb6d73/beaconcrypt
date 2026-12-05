-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishSourceLogProgram
/-! Actual source Finish success carries its own reached agreement, source first-record call and retained completed kernel into the installed Beacon object. Private stage metadata is derived from that same supported source operation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S A B : Type}
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable [material : PublicWrapperPlatform.Material] [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {I KemSK S Log : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {F : ∀ {A : Type}, m A → StateT S ProbComp A}
variable (hom : Cslib.IsMonadHom m (StateT S ProbComp) F)
variable (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
variable (note : Stage → Log)
private theorem installed (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (reply : RustM RegistrationBeaconRecordExecutor.Result) (application : alloc.vec.Vec U8)
    (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (returned : AdapterPublicFinishRecord.wrap self (AdapterPublicFinishRecord.result self.identity_key_kid reply) = .ok (.Some application, current)) :
    ∃ completed, reply = .ok (.Ok completed) ∧
      current = {self with
        identity_key_kid := completed.binding.assigned_key_id
        state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩} ∧
      application.val = completed.application.val := by
  cases reply with
  | fail error | div => cases returned
  | ok reply => cases reply with
    | Err control => cases returned
    | Ok completed =>
      rw [AdapterPublicFinishRecord.result, AdapterPublicWrapperCopy.install_exact] at returned
      change RustM.ok (core.option.Option.Some (show alloc.vec.Vec U8 from completed.application),
        ({self with
          identity_key_kid := completed.binding.assigned_key_id
          state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩} : beaconcrypt_public_wrapper.beacon.Beacon)) =
        RustM.ok (core.option.Option.Some application, current) at returned
      have pairEq := RustM.ok.inj returned
      have bytesEq := Option.some.inj (congrArg Prod.fst pairEq)
      exact ⟨completed, rfl, (congrArg Prod.snd pairEq).symm,
        (congrArg (fun bytes : alloc.vec.Vec U8 => bytes.val) bytesEq).symm⟩

include hom
/-- A successful source Finish suffix derives its own actual root birth, source record execution, exact stage and installed object. -/
theorem suffix_success (self : beaconcrypt_public_wrapper.beacon.Beacon) (effect : agreement.AgreementEffect)
    (application : alloc.vec.Vec U8) (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (past events : List Log) (before after : S)
    (supported : ((.ok (.Some application, current), events), after) ∈ support
      ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix setup wire trusted note self effect).run past)).run before)) :
    ∃ agreed initial completed, effect = .BeaconComplete agreed ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      (.ok (.Ok completed), after) ∈ support
        ((F (simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
          (RegistrationBeaconRecordExecutor.fromInitial initial))).run before) ∧
      events = past ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      current = {self with
        identity_key_kid := completed.binding.assigned_key_id
        state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩} ∧
      application.val = completed.application.val := by
  cases effect with
  | BeaconComplete agreed =>
    simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix,
      StateT.run_map, hom.map_map, StateT.run_map, support_map] at supported
    obtain ⟨⟨⟨answer, currentEvents⟩, currentSource⟩, called, same⟩ := supported
    have returned : AdapterPublicFinishRecord.wrap self (AdapterPublicFinishRecord.result self.identity_key_kid answer) =
        .ok (.Some application, current) := congrArg (fun result => result.1.1) same
    obtain ⟨completed, answerEq, stored, applicationEq⟩ := installed self answer application current returned
    have sourceEq : currentSource = after := congrArg Prod.snd same
    have eventsEq : currentEvents = events := congrArg (fun result => result.1.2) same
    rw [answerEq, sourceEq, eventsEq] at called
    cases began : registration.begin_beacon_completion agreed with
    | fail error | div =>
      simp [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.code, began, StateT.run_pure, hom.map_pure] at called
    | ok initial =>
      simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.code, began,
        RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.firstRecord, StateT.run, hom.map_map, map_apply] at called
      rw [support_map] at called
      obtain ⟨⟨recordReply, finished⟩, firstCalled, firstEq⟩ := called
      have replyEq : recordReply = .ok (.Ok completed) := congrArg (fun result => result.1.1) firstEq
      have finalEq : finished = after := congrArg Prod.snd firstEq
      have eventEq := congrArg (fun result => result.1.2) firstEq
      rw [replyEq] at eventEq
      rw [replyEq, finalEq] at firstCalled
      exact ⟨agreed, initial, completed, rfl, began, firstCalled, eventEq.symm, stored, applicationEq⟩
  | Rejected optional =>
    cases optional <;> simp [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix, StateT.run_pure, hom.map_pure] at supported
  | _ => simp [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix, StateT.run_pure, hom.map_pure] at supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut.suffix_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut.suffix_success
