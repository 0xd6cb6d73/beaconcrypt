-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconFrames
/-! Actual root admission, observed Server agreement, authentication, replay-aware retention and complete Accept retain the entire Beacon list. Full reached reference/cache/provider/World/frontend effects remain operational; no source projection or whole-method certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem observed_lift_beacons {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (frame : ∀ actual ∈ support (work.run before.2), beaconsH actual.2 = beaconsH before.2)
    (supported : result ∈ support ((liftObservedH work).run before)) :
    beaconsH result.2.2 = beaconsH before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run work before] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : Value × (List (Option Handle) × StateH n source P KemSK) =>
        beaconsH point.2.2) fields.2).trans (frame actual fields.1))

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem simulate_observed_beacons {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (OM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      beaconsH actual.2.2 = beaconsH before.2)
    (work : OracleComp spec Value) (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    beaconsH result.2.2 = beaconsH before.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => beaconsH state.2 = beaconsH before.2)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem root_leaf_beacons (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    beaconsH result.2 = beaconsH before :=
  if admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    Exists.elim (OracleComp.mem_support_map_peel _ _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted] at supported))
      (fun actual fields =>
        (congrArg (fun point : Option Handle × StateH n source P KemSK => beaconsH point.2) fields.2).trans rfl)
  else
    congrArg (fun point : Option Handle × StateH n source P KemSK => beaconsH point.2)
      (OracleComp.eq_of_mem_support_pure _
        (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted] at supported))

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem root_program_beacons (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index query).run before)) :
    beaconsH result.2.2 = beaconsH before.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff] at supported
  exact supported.elim (fun actual fields =>
    (congrArg (fun point : Bool × (List (Option Handle) × StateH n source P KemSK) => beaconsH point.2.2)
      (OracleComp.eq_of_mem_support_pure _ fields.2)).trans
        (root_leaf_beacons hmac index _ query.2 before.2 actual fields.1))

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem map_beacons {A Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) (finish : A → Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), beaconsH actual.2 = beaconsH before)
    (supported : result ∈ support ((finish <$> work).run before)) :
    beaconsH result.2 = beaconsH before :=
  Exists.elim (OracleComp.mem_support_map_peel _ _
    (show result ∈ support (Prod.map finish id <$> work.run before) from
      (by simpa only [StateT.run_map, Prod.map_def, id_eq] using supported)))
    (fun actual fields =>
      (congrArg (fun point : Value × StateH n source P KemSK => beaconsH point.2) fields.2).trans
        (frame actual fields.1))

private theorem retained_beacons_fields (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    beaconsH (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2 =
      beaconsH before := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready
      (frontendPartH before.1.1.server) <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult, actual] <;> rfl

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem retain_beacons (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before)) :
    beaconsH result.2 = beaconsH before :=
  (congrArg (fun point : RustM (Option Nat) × StateH n source P KemSK => beaconsH point.2)
    (OracleComp.eq_of_mem_support_pure _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run] at supported))).trans
        (retained_beacons_fields ready before)

variable {E I : Type} {base : OracleSpec I} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem server_driver_beacons (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before)) :
    beaconsH result.2.2 = beaconsH before.2 := by
  cases query with
  | inl rootQuery =>
      exact (root_program_beacons cfg.setup.hmac index rootQuery
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result
        (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run cfg.setup cfg.checks
          cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index rootQuery before]
          at supported)).trans (beacons_mask before.2)
  | inr oldQuery =>
      exact observed_lift_beacons _ before result
        (fun actual member => server_old_beacons cfg exposed oldQuery before.2 actual member) supported

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem authentication_beacons (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH cfg.setup.source.crypto source.verify query).run before)) :
    beaconsH result.2 = beaconsH before := by
  cases query with
  | hash request =>
      exact map_beacons
        (worldWorkH (effectsH (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))))
        (fun digest => .Some (RegistrationAuthenticationShared.digestArray digest)) before result
        (fun actual member => world_beacons _ before actual member)
        (by simpa only [authenticationCallbacksH, bind_pure_comp] using supported)
  | mldsa request => exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | ed25519 request => exact congrArg (fun point => beaconsH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem authenticate_beacons (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before)) :
    beaconsH result.2 = beaconsH before :=
  finish_native_beacons
    (simulateQ (authenticationCallbacksH cfg.setup.source.crypto source.verify) (RegistrationAuthenticationExecutor.begin pin packet))
    before result
    (fun actual member => simulate_beacons _ (authentication_beacons cfg) _ before actual member) supported

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem server_side_beacons
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH cfg.setup cfg.reserveRegistration query).run before)) :
    beaconsH result.2.2 = beaconsH before.2 := by
  cases query with
  | view | tick | pin =>
      simp only [serverSideH, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run, StateT.run_pure,
        pure_bind, map_pure] at supported
      exact congrArg (fun point : _ × (List (Option Handle) × StateH n source P KemSK) => beaconsH point.2.2)
        (OracleComp.eq_of_mem_support_pure _ supported)
  | authenticate pin packet =>
      exact observed_lift_beacons _ before result
        (fun actual member => authenticate_beacons cfg pin packet before.2 actual member) supported
  | reserve =>
      exact observed_lift_beacons _ before result
        (fun actual member => platform_beacons cfg.reserveRegistration before.2 actual member) supported

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem accept_handler_beacons (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index query).run before)) :
    beaconsH result.2.2 = beaconsH before.2 := by
  rcases query with (query | ready) | query
  · exact server_driver_beacons cfg exposed index query before result supported
  · exact observed_lift_beacons _ before result
      (fun actual member => retain_beacons ready before.2 actual member) supported
  · exact server_side_beacons cfg query before result supported

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem accept_beacons (index : Nat) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet).run before)) :
    beaconsH result.2 = beaconsH before := by
  simp only [acceptH, runObservedH, acceptObservedH, StateT.run] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK =>
        beaconsH point.2) fields.2).trans
        (simulate_observed_beacons _ (accept_handler_beacons cfg exposed index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)
          ([], before) actual fields.1))

/-- Actual root, observation and Current transitions retain the complete Beacon owner list while preserving every other reached effect. -/
theorem accept_interpreted_beacons (index : Nat) (packet : registration.InitPacket)
    (cells : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run before))) :
    beaconsH result.2 = beaconsH before :=
  accept_beacons cfg exposed index packet before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.map_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.map_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_beacons

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_beacons
