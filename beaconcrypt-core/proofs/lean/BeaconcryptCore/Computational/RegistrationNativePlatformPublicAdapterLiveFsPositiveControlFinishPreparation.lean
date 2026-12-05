-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlIdentityRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication
/-! Actual Beacon Finish preparation retains its saved owner and original mandatory response hashes. Structural World-only support is transported back to the same free source computation without a Native inverse or a caller success certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (OnlyWorld restrict)
variable {n : Nat} {KemSK Value : Type}

/-- Structural restriction changes only the query interface and retains every actual supported source result. -/
theorem world_restrict_supported
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (value : Value) (supported : value ∈ support (restrict work allowed)) :
    value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure original => exact supported
  | query_bind query next ih =>
    rcases query with worldQuery | other
    · change value ∈ support (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.World
        (n := n)).query worldQuery) >>= fun reply => restrict (next reply)
          (((OracleComp.allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply)) at supported
      obtain ⟨reply, _queried, continued⟩ := (mem_support_bind_iff _ _ _).mp supported
      exact (mem_support_bind_iff _ _ _).mpr ⟨reply, OracleComp.mem_support_query _ _,
        ih reply (((OracleComp.allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) continued⟩
    · exact False.elim (((OracleComp.allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

variable {source : RegistrationNativeMldsa.Source} {P : Type}

/-- Every actual frontend result has the same free owner/environment support preimage, with complete reached observations and H state retained separately. -/
theorem frontend_free_supported
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (supported : result ∈ support (simulateQ impl
      ((((frontendObservedH work quiet).run owners).run environment).run before))) :
    result.1 ∈ support ((work.run owners).run environment) := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset impl _ supported
  apply world_restrict_supported _ (quiet owners environment) result.1
  apply OracleComp.support_simulateQ_run'_subset
    (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    (restrict ((work.run owners).run environment) (quiet owners environment)) before
  rw [StateT.run'_eq, support_map]
  exact ⟨result, raw, rfl⟩

section Control
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (source)
variable {I : Type} {base : OracleSpec I}

/-- Every supported actual mandatory response prefix accepts the present control packet after both original hashes, retaining the same reached states. -/
theorem control_response_prefix_reply
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult ×
      RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK))
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (supported : result ∈ support (simulateQ impl
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted (some packet))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))).run owners).run environment).run before))) :
    ∃ digest, result.1.1.1 = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet digest)) := by
  have original := frontend_free_supported _ _ owners environment before result impl supported
  obtain ⟨request, adRequest, equation⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlResponseAuthentication.program
      (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup pending packet
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare, StateT.run_bind,
    mem_support_bind_iff] at original
  obtain ⟨middle, _updated, authenticated⟩ := original
  rw [equation] at authenticated
  simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at authenticated
  obtain ⟨hashed, _firstHash, afterFirst⟩ := authenticated
  obtain ⟨adHashed, _secondHash, returned⟩ := afterFirst
  exact ⟨adHashed.1.1, congrArg (fun actual => actual.1.1) returned⟩

local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)

/-- Actual active preparation reaches the saved authenticated owner/scalar after its real moved-state prefix, without a caller response-success law. -/
theorem control_prepare_active_supported
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    ∃ digest, ∃ result : ((Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
      (List (Option CellService.Handle) × StateH n control P KemSK),
      result ∈ support (simulateQ impl
        ((((prepareActiveH setup index owner oneTime pending aborted (some packet)).run owners).run environment).run before)) ∧
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) := by
  let prefixWork : BM (n := n) (source := control) (P := P) (KemSK := KemSK)
      (RustM RegistrationResponseExecutor.ResponseResult) := frontendObservedH
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted (some packet))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))
  obtain ⟨middle, called⟩ := OracleComp.support_nonempty
    (simulateQ impl ((((prefixWork.run owners).run environment).run before)))
  obtain ⟨digest, accepted⟩ := control_response_prefix_reply setup index pending aborted packet owners environment
    before middle impl called
  refine ⟨digest, (((.authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest),
    middle.1.1.2), middle.1.2), middle.2), ?_, rfl⟩
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff]
  refine ⟨middle, called, ?_⟩
  rw [accepted]
  simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff]

/-- The actual present InitSent branch is exactly its original moved-state active prefix; no response or agreement outcome is supplied. -/
theorem prepare_finish_active_run
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime) :
    (((prepareFinishH setup index (some packet)).run owners).run environment).run before =
      (((prepareActiveH setup index owner oneTime pending
        ⟨pending.control.expected_server_binding.identity_key_id⟩ (some packet)).run owners).run environment).run before := by
  simp only [prepareFinishH, StateT.run_bind, StateT.run_get, pure_bind, found, phase]
  rfl

/-- The actual InitSent owner reaches successful H preparation with the same owner/scalar and present response, retaining the genuine full poststate. -/
theorem control_prepare_finish_supported
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner control)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (impl : QueryImpl (CellService.Spec + unifSpec) ProbComp) :
    ∃ digest, ∃ result : ((Prepared control × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
      (List (Option CellService.Handle) × StateH n control P KemSK),
      result ∈ support (simulateQ impl
        ((((prepareFinishH setup index (some packet)).run owners).run environment).run before)) ∧
      result.1.1.1 = .authenticated owner oneTime (RegistrationResponseExecutor.acceptedResponse pending packet digest) := by
  obtain ⟨digest, result, called, accepted⟩ := control_prepare_active_supported setup index owner oneTime pending
    ⟨pending.control.expected_server_binding.identity_key_id⟩ packet owners environment before impl
  refine ⟨digest, result, ?_, accepted⟩
  rw [prepare_finish_active_run setup index owner oneTime pending packet owners environment before found phase]
  exact called

end Control

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_restrict_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_restrict_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_free_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_free_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_prefix_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_prefix_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_finish_active_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.prepare_finish_active_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_supported
