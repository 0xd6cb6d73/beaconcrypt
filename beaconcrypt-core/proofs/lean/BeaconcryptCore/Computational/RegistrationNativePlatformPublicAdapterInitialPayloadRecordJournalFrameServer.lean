-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformServerOpenControl
/-! The actual indexed Server acceptance prefix preserves the fine record-journal quotient. Original local primitive state, source request instrumentation, pin authentication, replay, shared reservations and public reference retention all remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer
open RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrame
open RegistrationServerReferenceCompiler (Environment)
variable {n : Nat} {I KemSK A : Type} {base : OracleSpec I}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem env_interpret {Index : Type} {queries : OracleSpec Index}
    (implementation : QueryImpl queries m) (work : StateT Environment (OracleComp queries) A)
    (framed : RegistrationStateView.Stable erase work) :
    RegistrationStateView.Stable erase (fun env => simulateQ implementation (work.run env)) := by
  intro env
  have same := congrArg (simulateQ implementation) (framed env)
  simpa only [StateT.run, simulateQ_map] using same

theorem compiler_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    RegistrationStateView.Stable erase (RegistrationWorldAgreementCompiler.compiler (n := n) setup.source
      (RegistrationServerRoleBackend.localBackend setup checks) query) := by
  intro env
  simp only [RegistrationWorldAgreementCompiler.compiler, StateT.run, Functor.map_map, Prod.map, id_eq,
    RegistrationBeaconReferenceNativeRecord.erase]

theorem old_backend_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    RegistrationStateView.Stable erase (RegistrationServerReferenceCompiler.backend (n := n) setup checks query) :=
  env_interpret _ _ (compiler_frame setup checks query)

/-- Indexed encapsulation retains the same shared KEM getter, and every other callback retains its actual original local source computation. -/
theorem backend_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationAgreementExecutor.Spec.Domain) :
    RegistrationStateView.Stable erase (RegistrationNativeKemReferenceCompiler.backend (n := n) setup checks query) := by
  cases query <;> first
    | exact env_interpret _ _ (old_backend_frame setup checks _)
    | (intro env; simp only [RegistrationNativeKemReferenceCompiler.backend, StateT.run, Functor.map_map,
        Prod.map, id_eq, RegistrationBeaconReferenceNativeRecord.erase])

/-- Every actual verified-root collection branch preserves the quotient internally. -/
theorem collect_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    RegistrationStateView.Stable erase (RegistrationNativeKemReferenceCompiler.collect (n := n) setup checks packet authenticated) := by
  unfold RegistrationNativeKemReferenceCompiler.collect
  apply RegistrationStateView.program_stable erase erase_idem
  intro query
  cases query <;> simp only [PqxdhServerStaticDhSource.prefixImpl, RegistrationAgreementInterpreter.prepImpl]
  all_goals first
    | exact RegistrationStateView.program_stable erase erase_idem _ (backend_frame setup checks) _
    | exact RegistrationStateView.bind_stable erase _ _ (env_modify_frame _ (fun _ => rfl))
        (fun _ => RegistrationStateView.pure_stable erase erase_idem _)

theorem local_agreement_frame (implementation : QueryImpl (RegistrationNativeKemReferenceCompiler.Spec n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    RegistrationStateView.Stable erase (RegistrationNativePlatformServerOpenKernel.localAgreement implementation setup checks packet authenticated) := by
  unfold RegistrationNativePlatformServerOpenKernel.localAgreement
  apply env_interpret
  apply RegistrationStateView.bind_stable erase _ _ (collect_frame setup checks packet authenticated)
  intro input
  cases input with
  | none => exact RegistrationStateView.pure_stable erase erase_idem _
  | some input => exact env_external_frame _

theorem agreement_frame (implementation : QueryImpl (RegistrationNativeKemReferenceCompiler.Spec n KemSK) m)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Frame (RegistrationNativePlatformServerOpenKernel.agreement implementation setup checks packet authenticated) := by
  rw [RegistrationNativePlatformServerOpenKernel.agreement_factor]
  exact lift_frame _ (local_agreement_frame implementation setup checks packet authenticated)

omit [LawfulMonad m] in
private theorem pure_apply {X : Type} (value : X) (env : Environment) :
    (pure value : StateT Environment m X) env = pure (value, env) := rfl

theorem retain_frame (ready : RegistrationServerReferenceRoot.Ready) :
    Frame (RegistrationNativePlatformServerReferenceAccept.retain (m := m) ready) := by
  intro server env
  cases retained : RegistrationServerMaterialFrontend.retain ready server with
  | fail error | div => simp only [RegistrationNativePlatformServerReferenceAccept.retain, StateT.run, retained, pure_apply, map_pure,
      observe, erase_idem]
  | ok result => simp only [RegistrationNativePlatformServerReferenceAccept.retain, StateT.run, retained, pure_apply, map_pure,
      observe, erase_idem]

/-- Actual owned replay and successful reservation precede the same indexed agreement and retention callback. -/
theorem after_authentication_frame (implementation : QueryImpl (RegistrationNativeKemReferenceCompiler.Spec n KemSK) m)
    (reserve : m Bool) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Frame (RegistrationNativePlatformServerOpenControl.afterAuthentication implementation reserve setup checks packet authenticated) := by
  unfold RegistrationNativePlatformServerOpenControl.afterAuthentication
  apply bind_frame _ _ get_frame
  intro server
  split
  · exact pure_frame _
  · apply bind_frame _ _ (external_frame _)
    intro admitted
    cases admitted with
    | false => exact pure_frame _
    | true =>
      apply bind_frame _ _ (agreement_frame implementation setup checks packet authenticated)
      intro accepted
      cases accepted with
      | fail error | div => exact pure_frame _
      | ok optional => cases optional with
        | none => exact pure_frame _
        | some ready => exact retain_frame ready

/-- Pin failures and every literal authentication outcome preserve the actual source journal quotient. -/
theorem after_pin_frame (implementation : QueryImpl (RegistrationNativeKemReferenceCompiler.Spec n KemSK) m)
    (reserve : m Bool) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket) (result : RegistrationNativeServerPinRecompute.PinReply) :
    Frame (RegistrationNativePlatformServerOpenControl.afterPin implementation reserve setup checks verify packet result) := by
  cases result with
  | fail error | div => exact pure_frame _
  | ok optional => cases optional with
    | none => exact pure_frame _
    | some pin =>
      simp only [RegistrationNativePlatformServerOpenControl.afterPin]
      apply bind_frame _ _ (external_frame _)
      intro checked
      cases checked with
      | fail error | div => exact pure_frame _
      | ok result =>
        rcases result with ⟨events, status⟩
        cases status <;> first
          | exact after_authentication_frame implementation reserve setup checks packet _
          | exact pure_frame _

/-- The complete actual open indexed Accept needs no source or run equality premise to ignore earlier fine record markers. -/
theorem accept_frame (implementation : QueryImpl (RegistrationNativeKemReferenceCompiler.Spec n KemSK) m)
    (reserve : m Bool) (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (verify : MldsaTranscriptAuth.Verify) (packet : registration.InitPacket) :
    Frame (RegistrationNativePlatformServerOpenControl.accept implementation reserve setup checks verify packet) := by
  unfold RegistrationNativePlatformServerOpenControl.accept
  apply bind_frame _ _ get_frame
  intro server
  apply bind_frame _ _ (external_frame _)
  intro result
  exact after_pin_frame implementation reserve setup checks verify packet result

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.compiler_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.compiler_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.old_backend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.old_backend_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.backend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.backend_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.collect_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.collect_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.local_agreement_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.local_agreement_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.agreement_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.agreement_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.retain_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.retain_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.after_authentication_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.after_authentication_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.after_pin_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.after_pin_frame
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.accept_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordJournalFrameServer.accept_frame
