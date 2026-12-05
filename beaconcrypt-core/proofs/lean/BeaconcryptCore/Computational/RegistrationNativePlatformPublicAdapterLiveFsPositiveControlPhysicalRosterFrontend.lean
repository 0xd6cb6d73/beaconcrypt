-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalRoster
import BeaconcryptCore.Computational.RegistrationNativeBeaconPrefixSafe
/-! Original all-reply frontend syntax certificates are transported structurally through the accepted World-only compiler before interpreting the actual H callbacks. No Native success or rendered-kernel inverse is used. -/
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

private theorem safe_world_physical (query : (EnvEffects n).Domain)
    (allowed : RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK) (.inl query)) :
    PhysicalRosterQuiet query := by
  cases query with
  | inl coin => trivial
  | inr capability => cases capability <;> trivial

/-- The accepted proof-directed World-only compiler preserves the stronger original physical-owner syntax certificate on every continuation and reply. -/
theorem restrict_physical_roster_safe
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (worldOnly : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (safe : work.AllQueriesSatisfy (RegistrationNativeWorldOwnerFrame.Safe (KemSK := KemSK))) :
    (restrict work worldOnly).AllQueriesSatisfy PhysicalRosterQuiet := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at worldOnly safe
    cases query with
    | inl request =>
      change (liftM ((EnvEffects n).query request) >>= fun reply =>
        restrict (next reply) (worldOnly.2 reply)).AllQueriesSatisfy PhysicalRosterQuiet
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 (safe_world_physical request safe.1))
        (fun reply => ih reply (worldOnly.2 reply) (safe.2 reply))
    | inr query => exact False.elim worldOnly.1

/-- The actual H frontend retains its full physical owner roster from the same full result, using local original syntax certificates rather than a success projection. -/
theorem frontend_physical_roster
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
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  exact observed_world_program_physical_roster cells _
    (restrict_physical_roster_safe _ (quiet owners environment) (safe owners environment)) before result supported

/-- Each literal actual Beacon record callback internally supplies both original all-reply certificates and preserves the entire physical roster under every same interpreter. -/
theorem beacon_record_physical_roster {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Request)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((RegistrationRecordPrimitives.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((beaconRecordsH setup wire query).run owners).run environment).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 :=
  frontend_physical_roster cells _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.record_quiet setup wire query)
    (RegistrationNativeBeaconPrefixSafe.record_safe setup wire query) owners environment before result supported

/-- Adaptive actual initial-opening record programs retain the same whole physical roster through every genuine callback result and reached local state. -/
theorem beacon_record_program_physical_roster {I : Type} {base : OracleSpec I}
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRecordPrimitives.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((((simulateQ (beaconRecordsH setup wire) work).run owners).run environment).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, called, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (beacon_record_physical_roster cells setup wire query owners environment before actual called)

/-- The actual response-authentication frontend keeps the physical roster with every original hash/verification outcome and full reached state; both syntax obligations are internal. -/
theorem beacon_authentication_physical_roster {I : Type} {base : OracleSpec I}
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
    physicalRosterH result.2.2 = physicalRosterH before.2 :=
  frontend_physical_roster cells _ _
    (RegistrationNativeBeaconPrefixSafe.simulate_safe _ (RegistrationNativeBeaconPrefixSafe.authentication_safe setup) work)
    owners environment before result supported

private theorem prepare_prefix_safe {I : Type} {base : OracleSpec I}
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

/-- The original moved-local-state and mandatory-authentication prefix preserves the physical roster on every actual reply; this does not include the separate physical rejection callback. -/
theorem beacon_prepare_prefix_physical_roster {I : Type} {base : OracleSpec I}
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
    physicalRosterH result.2.2 = physicalRosterH before.2 :=
  frontend_physical_roster cells _ _ (prepare_prefix_safe setup index pending aborted packet)
    owners environment before result supported

/-- With the literal configured present packet, original response admission internally selects the authenticated branch; the same full active-preparation result retains its incoming physical roster. -/
theorem control_prepare_active_physical_roster {I : Type} {base : OracleSpec I}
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
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  simp only [prepareActiveH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  obtain ⟨digest, accepted⟩ := control_response_prefix_reply setup index pending aborted packet
    owners environment before middle cells called
  rw [accepted] at continued
  simp only [prepareChoiceH, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at continued
  cases continued
  exact beacon_prepare_prefix_physical_roster cells setup index pending aborted (some packet)
    owners environment before middle called

/-- The actual present InitSent Finish-preparation call internally uses the original active branch, retaining the whole physical roster from the same full result. Owner lookup and local phase are only the concrete prefix boundary. -/
theorem control_prepare_finish_physical_roster {I : Type} {base : OracleSpec I}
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
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  rw [prepare_finish_active_run setup index owner oneTime pending packet owners environment before found phase] at supported
  exact control_prepare_active_physical_roster cells setup index owner oneTime pending
    ⟨pending.control.expected_server_binding.identity_key_id⟩ packet owners environment before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.restrict_physical_roster_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.restrict_physical_roster_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_record_program_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_authentication_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_authentication_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_prepare_prefix_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.beacon_prepare_prefix_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_active_physical_roster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prepare_finish_physical_roster
