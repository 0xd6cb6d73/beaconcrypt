-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlFrontendKernel
/-! Actual Beacon preparation and record callbacks preserve the entire opaque optional Server store at the same reached H state. Original all-reply syntax certificates supply the local query exclusions internally; roster and root-reference frames are distinct. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (OnlyWorld restrict)
open PqxdhRecordLiftInterface
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private theorem store_world_quiet (query : (EnvEffects n).Domain)
    (safe : RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query)) :
    ((fun request : (EnvEffects n).Domain => match request with
      | .inl _ => True
      | .inr capability => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet capability) query) := by
  cases query with
  | inl coin => trivial
  | inr capability => cases capability <;> trivial

private theorem restrict_store_safe
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (worldOnly : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (safe : work.AllQueriesSatisfy (RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK))) :
    (restrict work worldOnly).AllQueriesSatisfy
      (fun query => RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at worldOnly safe
    cases query with
    | inl request =>
      change (liftM ((EnvEffects n).query request) >>= fun reply =>
        restrict (next reply) (worldOnly.2 reply)).AllQueriesSatisfy _
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 safe.1)
        (fun reply => ih reply (worldOnly.2 reply) (safe.2 reply))
    | inr query => exact False.elim worldOnly.1

private theorem observed_effect_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (query : (EnvEffects n).Domain)
    (quiet : RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query))
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : (EnvEffects n).Range query × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((liftObservedH (finishNativeH (worldWorkH (effectsH query)))).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  have raw := PqxdhDeploymentEnvironment.support_simulateQ_subset cells _ supported
  exact observed_lift_server_store _ before result
    (fun actual member => finish_native_server_store _ before.2 actual
      (fun body entered => world_server_store _ before.2 body
        (fun reached called => effects_server_store query (store_world_quiet query quiet) before.2.1.1.server.world.world reached called) entered)
      member) raw

private theorem observed_world_program_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : OracleComp (EnvEffects n) A)
    (quiet : work.AllQueriesSatisfy (fun query => RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query)))
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : A × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query)))) work).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure] at supported
    cases OracleComp.eq_of_mem_support_pure _ supported
    rfl
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at quiet
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
    exact supported.elim (fun middle fields =>
      (ih middle.1 (quiet.2 middle.1) middle.2 result fields.2).trans
        (observed_effect_server_store cells query quiet.1 before middle fields.1))

/-- The actual H frontend retains its full optional Server store from the same full result, using local original syntax certificates rather than a success projection. -/
theorem frontend_server_store
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (safe : RegistrationNativeBeaconPrefixSafe.Work work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((frontendObservedH work quiet).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  exact observed_world_program_server_store cells _
    (restrict_store_safe _ (quiet owners environment) (safe owners environment)) before result supported

/-- Each literal actual Beacon record callback internally supplies both original all-reply certificates and preserves the entire optional Server store under every same interpreter. -/
theorem beacon_record_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Request)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RegistrationRecordPrimitives.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconRecordsH setup wire query).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 :=
  frontend_server_store cells _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet setup wire query)
    (RegistrationNativeBeaconPrefixSafe.record_safe setup wire query) owners environment before result supported

/-- Adaptive actual initial-opening record programs retain the same whole optional Server store through every genuine callback result and reached local state. -/
theorem beacon_record_program_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (beaconRecordsH setup wire) work).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (beacon_record_server_store cells setup wire query owners environment before actual called)

/-- The actual response-authentication frontend keeps the optional Server store with every original hash/verification outcome and full reached state; both syntax obligations are internal. -/
theorem beacon_authentication_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((frontendObservedH (simulateQ (RegistrationNativeBeaconFrontend.authentication setup source) work)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet _ _
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.authentication_quiet setup) work)).run owners).run
            environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 :=
  frontend_server_store cells _ _
    (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (RegistrationNativeBeaconPrefixSafe.authentication_safe setup) work)
    owners environment before result supported

private theorem prepare_store_prefix_safe {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket) :
    RegistrationNativeBeaconPrefixSafe.Work
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
        (n := n) (source := source) (Auxiliary := RegistrationServerRoleBackend.State)
        setup index pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  apply RegistrationNativeBeaconPrefixSafe.bind_safe
  · intro owners environment
    exact allQueriesSatisfy_pure _ _
  · intro unused
    exact RegistrationNativeBeaconPrefixSafe.simulate_safe _
      (RegistrationNativeBeaconPrefixSafe.authentication_safe setup) _

/-- The original moved-local-state and mandatory-authentication prefix preserves the optional Server store on every actual reply; this does not include the separate physical rejection callback. -/
theorem beacon_prepare_prefix_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult ×
      RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)).run
          owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 :=
  frontend_server_store cells _ _ (prepare_store_prefix_safe setup index pending aborted packet)
    owners environment before result supported

/-- With the literal configured present packet, original response admission internally selects the authenticated branch; the same full active-preparation result retains its incoming optional Server store. -/
theorem control_prepare_active_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n
      RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared
      RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source ×
      RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n
        RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((prepareActiveH setup index owner oneTime pending aborted (some packet)).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  obtain ⟨digest, accepted⟩ := control_response_prefix_reply setup index pending aborted packet
    owners environment before middle cells called
  rw [accepted] at continued
  simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at continued
  cases continued
  exact beacon_prepare_prefix_server_store cells setup index pending aborted (some packet)
    owners environment before middle called

/-- The actual present InitSent Finish-preparation call internally uses the original active branch, retaining the whole optional Server store from the same full result. Owner lookup and local phase are only the concrete prefix boundary. -/
theorem control_prepare_finish_server_store {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (pending : registration.BeaconPending)
    (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source)
    (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n
      RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation.Prepared
      RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source ×
      RegistrationNativeBeaconFrontend.State RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n
        RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source P KemSK))
    (found : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime)
    (supported : result ∈ support (simulateQ cells
      ((((prepareFinishH setup index (some packet)).run owners).run environment).run before))) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rw [prepare_finish_active_run setup index owner oneTime pending packet owners environment before found phase] at supported
  exact control_prepare_active_server_store cells setup index owner oneTime pending
    ⟨pending.control.expected_server_binding.identity_key_id⟩ packet owners environment before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_authentication_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_authentication_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_prepare_prefix_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_prepare_prefix_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_server_store
