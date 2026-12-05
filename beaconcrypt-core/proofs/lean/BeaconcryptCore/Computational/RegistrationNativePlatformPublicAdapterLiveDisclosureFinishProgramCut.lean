-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields
/-! A successful source Finish has its authentication, agreement and first-record executions in the same stateful run. The reached root is obtained from that agreement execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable [material : PublicWrapperPlatform.Material] [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {I KemSK S Log : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable {m : Type → Type} [Monad m] [LawfulMonad m]
variable {F : ∀ {A : Type}, m A → StateT S ProbComp A}
variable (hom : Cslib.IsMonadHom m (StateT S ProbComp) F)
variable (trusted : QueryImpl (RegistrationNativeBeaconFrontend.Trusted n KemSK) m)
variable (note : Stage → Log)

include hom
omit material ed in
private theorem lift_bind_cut {A B : Type} (work : m A)
    (next : A → StateT (List Log) m B)
    (value : B) (past events : List Log) (before after : S)
    (supported : ((value, events), after) ∈ support
      ((F ((StateT.lift work >>= next).run past)).run before)) :
    ∃ answer middle, (answer, middle) ∈ support ((F work).run before) ∧
      ((value, events), after) ∈ support ((F ((next answer).run past)).run middle) := by
  simp only [StateT.run_bind, StateT.run_lift, hom.map_bind, bind_assoc, pure_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨answer, middle⟩, called, continued⟩ := supported
  exact ⟨answer, middle, called, continued⟩

variable [platform : PublicWrapperPlatform.Platform] [PublicWrapperPlatform.CryptoOperations]
variable [crypto : CryptoOperations (RustT m)]
variable {mlSource : RegistrationNativeMldsa.Source}
variable (view : AdapterPublicWrapperState.MaterialView mlSource KemSK)
variable (model : AdapterPublicAgreementCommonModel.Model (m := m) setup view)

omit platform [PublicWrapperPlatform.CryptoOperations] in
private theorem accepted_cut (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (authenticated : registration.AuthenticatedResponse)
    (application : alloc.vec.Vec U8) (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (past events : List Log) (before after : S)
    (supported : ((.ok (.Some application, current), events), after) ∈ support
      ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.accepted setup wire trusted note view model
        self prekey oneTime kem authenticated).run past)).run before)) :
    ∃ effect middle,
      (.ok effect, middle) ∈ support
        ((F (simulateQ (AdapterPublicAgreementCapture.implementation model
          (AdapterPublicAgreementBeaconMaterial.registrationKeys self prekey oneTime kem))
          (RegistrationAgreementExecutor.beacon authenticated))).run before) ∧
      ((.ok (.Some application, current), events), after) ∈ support
        ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix setup wire trusted note self effect).run past)).run middle) := by
  unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.accepted at supported
  obtain ⟨reply, middle, called, continued⟩ := lift_bind_cut hom _ _ _ past events before after supported
  cases reply with
  | fail error | div => simp only [hom.map_pure, StateT.run_pure, mem_support_pure_iff] at continued; cases continued
  | ok effect => exact ⟨effect, middle, called, continued⟩

omit platform [PublicWrapperPlatform.CryptoOperations] in
/-- Success determines the actual authentication and agreement prefix, the same-run first-record root, and the exact object installed by the source controller. -/
theorem program_success (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (application : alloc.vec.Vec U8) (current : beaconcrypt_public_wrapper.beacon.Beacon)
    (past events : List Log) (before after : S)
    (supported : ((.ok (.Some application, current), events), after) ∈ support
      ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup wire trusted note view model self input).run past)).run before)) :
    ∃ pending prekey oneTime kem control authenticated agreed initial completed authAfter recordBefore,
      self.state = .InitSent pending prekey oneTime kem ∧
      pending.aborted_state = .ok control ∧
      (.ok (.Ok authenticated), authAfter) ∈ support
        ((F (simulateQ (RegistrationNativePlatformSdkFinishDictionaries.authentication (source := mlSource) setup trusted)
          (RegistrationResponseExecutor.begin pending
            (RegistrationNativeConcreteCodec.wire.decodeResponse (TranscriptAuthParts.absSlice input))))).run before) ∧
      (.ok (.BeaconComplete agreed), recordBefore) ∈ support
        ((F (simulateQ (AdapterPublicAgreementCapture.implementation model
          (AdapterPublicAgreementBeaconMaterial.registrationKeys {self with state := .Aborted control} prekey oneTime kem))
          (RegistrationAgreementExecutor.beacon authenticated))).run authAfter) ∧
      registration.begin_beacon_completion agreed = .ok initial ∧
      (.ok (.Ok completed), after) ∈ support
        ((F (simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
          (RegistrationBeaconRecordExecutor.fromInitial initial))).run recordBefore) ∧
      events = past ++ [note (.beaconFirstRecord initial (.ok (.Ok completed)))] ∧
      current = {self with
        identity_key_kid := completed.binding.assigned_key_id
        state := .Established completed.control completed.binding ⟨⟨some completed.kernel⟩⟩} ∧
      application.val = completed.application.val := by
  unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program at supported
  cases phase : self.state with
  | InitSent pending prekey oneTime kem =>
    simp only [phase] at supported
    cases aborted : pending.aborted_state with
    | fail error | div => simp only [aborted, hom.map_pure, StateT.run_pure, mem_support_pure_iff] at supported; cases supported
    | ok control =>
      simp only [aborted] at supported
      obtain ⟨reply, authAfter, authCalled, continued⟩ := lift_bind_cut hom _ _ _ past events before after supported
      cases reply with
      | fail error | div =>
        simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.afterAuthentication,
          hom.map_pure, StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
      | ok reply => cases reply with
        | Err refused =>
          cases refused <;>
          simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.afterAuthentication,
            hom.map_pure, StateT.run_pure, mem_support_pure_iff] at continued <;>
          cases continued
        | Ok authenticated =>
          obtain ⟨effect, recordBefore, agreementCalled, suffixCalled⟩ := accepted_cut setup wire hom trusted note view model
            {self with state := .Aborted control} prekey oneTime kem authenticated application current
            past events authAfter after continued
          obtain ⟨agreed, initial, completed, effectEq, began, recordCalled, logEq, stored, bytesEq⟩ :=
            RegistrationNativePlatformPublicAdapterLiveDisclosureFinishCut.suffix_success setup wire hom trusted note
              {self with state := .Aborted control} effect application current past events recordBefore after suffixCalled
          rw [effectEq] at agreementCalled
          exact ⟨pending, prekey, oneTime, kem, control, authenticated, agreed, initial, completed, authAfter, recordBefore,
            rfl, aborted, authCalled, agreementCalled, began, recordCalled, logEq, stored, bytesEq⟩
  | _ => simp only [phase, hom.map_pure, StateT.run_pure, mem_support_pure_iff] at supported; cases supported

omit platform [PublicWrapperPlatform.CryptoOperations] crypto [LawfulMonad m] in
private theorem pure_current (self current : beaconcrypt_public_wrapper.beacon.Beacon)
    (past events : List Log) (before after : S)
    (supported : ((RustM.ok (.None, current), events), after) ∈ support
      ((F ((pure (RustM.ok (.None, self)) : StateT (List Log) m (RustM AdapterPublicFinishBody.Result)).run past)).run before)) :
    current = self := by
  simp only [StateT.run_pure, hom.map_pure, StateT.run_pure, mem_support_pure_iff] at supported
  exact congrArg Prod.snd (RustM.ok.inj (congrArg (fun result => result.1.1) supported))

omit platform [PublicWrapperPlatform.CryptoOperations] crypto in
private theorem suffix_none (self : beaconcrypt_public_wrapper.beacon.Beacon) (effect : agreement.AgreementEffect)
    (current : beaconcrypt_public_wrapper.beacon.Beacon) (past events : List Log) (before after : S)
    (empty : RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel self.state = none)
    (supported : ((.ok (.None, current), events), after) ∈ support
      ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix setup wire trusted note self effect).run past)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel current.state = none := by
  cases effect with
  | BeaconComplete agreed =>
    simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix,
      StateT.run_map, hom.map_map, StateT.run_map, support_map] at supported
    obtain ⟨⟨⟨reply, _events⟩, _source⟩, _called, same⟩ := supported
    have returned : AdapterPublicFinishRecord.wrap self (AdapterPublicFinishRecord.result self.identity_key_kid reply) =
        .ok (.None, current) := congrArg (fun result => result.1.1) same
    cases reply with
    | fail error | div => cases returned
    | ok reply => cases reply with
      | Err refused =>
        have currentEq : current = {self with state := .Aborted refused} :=
          (congrArg Prod.snd (RustM.ok.inj returned)).symm
        rw [currentEq]
        rfl
      | Ok completed =>
        rw [AdapterPublicFinishRecord.result, AdapterPublicWrapperCopy.install_exact] at returned
        have impossible : some (show alloc.vec.Vec U8 from completed.application) = none :=
          congrArg Prod.fst (RustM.ok.inj returned)
        cases impossible
  | Rejected optional =>
    cases optional with
    | none =>
      rw [pure_current hom self current past events before after supported]
      exact empty
    | some refused =>
      rw [pure_current hom {self with state := .Aborted refused} current past events before after supported]
      rfl
  | _ =>
    rw [pure_current hom self current past events before after supported]
    exact empty

omit platform [PublicWrapperPlatform.CryptoOperations] in
/-- A normal rejected or inactive Finish preserves the selected source kernel, including an already established session. -/
theorem program_none_kernel (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (current : beaconcrypt_public_wrapper.beacon.Beacon) (past events : List Log) (before after : S)
    (supported : ((.ok (.None, current), events), after) ∈ support
      ((F ((RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup wire trusted note view model self input).run past)).run before)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel current.state =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.beaconKernel self.state := by
  unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program at supported
  cases phase : self.state with
  | InitSent pending prekey oneTime kem =>
    simp only [phase] at supported
    cases aborted : pending.aborted_state with
    | fail error | div => simp only [aborted, hom.map_pure, StateT.run_pure, mem_support_pure_iff] at supported; cases supported
    | ok control =>
      simp only [aborted] at supported
      obtain ⟨reply, authAfter, _authCalled, continued⟩ := lift_bind_cut hom _ _ _ past events before after supported
      cases reply with
      | fail error | div =>
        simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.afterAuthentication,
          hom.map_pure, StateT.run_pure, mem_support_pure_iff] at continued
        cases continued
      | ok reply => cases reply with
        | Err refused => cases refused with
          | Rejected rejected =>
            rw [pure_current hom {self with state := .InitSent rejected.pending prekey oneTime kem} current past events authAfter after continued]
            rfl
          | Aborted refused =>
            rw [pure_current hom {self with state := .Aborted refused} current past events authAfter after continued]
            rfl
        | Ok authenticated =>
          unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.afterAuthentication
            RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.accepted at continued
          obtain ⟨reply, recordBefore, _agreementCalled, suffixCalled⟩ := lift_bind_cut hom _ _ _ past events authAfter after continued
          cases reply with
          | fail error | div => simp only [hom.map_pure, StateT.run_pure, mem_support_pure_iff] at suffixCalled; cases suffixCalled
          | ok effect =>
            exact suffix_none setup wire hom trusted note {self with state := .Aborted control} effect
              current past events recordBefore after rfl suffixCalled
  | _ =>
    simp only [phase] at supported
    have currentEq := pure_current hom self current past events before after supported
    rw [currentEq, phase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_success
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_none_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFinishProgramCut.program_none_kernel
