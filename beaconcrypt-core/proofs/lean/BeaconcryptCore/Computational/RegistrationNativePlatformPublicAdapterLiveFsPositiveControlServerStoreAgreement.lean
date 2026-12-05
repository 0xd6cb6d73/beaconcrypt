-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlServerStoreCallbacks
/-! Actual Server agreement keeps the complete optional record Server while retaining the ordinary backend, root, journal, observation and retention effects. These local frame proofs are composed through the unchanged actual driver and Current controller; they provide no source or success promise. -/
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

/-- Lifting actual H work retains its full reached Server store and the original observation carrier. -/
theorem observed_lift_server_store {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (frame : ∀ actual ∈ support (work.run before.2), serverStoreH actual.2 = serverStoreH before.2)
    (supported : result ∈ support ((liftObservedH work).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run work before] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : Value × (List (Option Handle) × StateH n source P KemSK) =>
        serverStoreH point.2.2) fields.2).trans (frame actual fields.1))

/-- Actual observed query frames lift through any unchanged adaptive program with every reached state retained. -/
theorem simulate_observed_server_store {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (OM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      serverStoreH actual.2.2 = serverStoreH before.2)
    (work : OracleComp spec Value) (before : List (Option Handle) × StateH n source P KemSK)
    (result : Value × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => serverStoreH state.2 = serverStoreH before.2)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

/-- The actual pre-call Server request journal preserves the entire store and retains its original masks and chronology. -/
theorem server_request_store (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((serverRequestH request).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  congrArg (fun point : Unit × StateH n source P KemSK => serverStoreH point.2)
    (OracleComp.eq_of_mem_support_pure _ (by simpa only [server_journal_run] using supported))

/-- Complete unchanged H programs preserve the full store when their actual handlers internally close every query. -/
theorem simulate_all_server_store {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      serverStoreH actual.2 = serverStoreH before)
    (work : OracleComp spec Value) (before : StateH n source P KemSK)
    (result : Value × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => serverStoreH state = serverStoreH before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

/-- Every actual admitted or refused root leaf retains the full Server store while updating its real references and receipts. -/
theorem root_leaf_server_store (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  if admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    Exists.elim (OracleComp.mem_support_map_peel _ _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted] at supported))
      (fun actual fields =>
        (congrArg (fun point : Option Handle × StateH n source P KemSK => serverStoreH point.2) fields.2).trans rfl)
  else
    congrArg (fun point : Option Handle × StateH n source P KemSK => serverStoreH point.2)
      (OracleComp.eq_of_mem_support_pure _
        (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted] at supported))

/-- Actual root presence appends its original guarded observation while retaining the same reached Server store. -/
theorem root_program_server_store (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index query).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff] at supported
  exact supported.elim (fun actual fields =>
    (congrArg (fun point : Bool × (List (Option Handle) × StateH n source P KemSK) => serverStoreH point.2.2)
      (OracleComp.eq_of_mem_support_pure _ fields.2)).trans
        (root_leaf_server_store hmac index _ query.2 before.2 actual fields.1))

/-- A reply-only map preserves the same full reached Server store of its actual body. -/
theorem map_server_store {A Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) (finish : A → Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), serverStoreH actual.2 = serverStoreH before)
    (supported : result ∈ support ((finish <$> work).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  Exists.elim (OracleComp.mem_support_map_peel _ _
    (show result ∈ support (Prod.map finish id <$> work.run before) from
      (by simpa only [StateT.run_map, Prod.map_def, id_eq] using supported)))
    (fun actual fields =>
      (congrArg (fun point : Value × StateH n source P KemSK => serverStoreH point.2) fields.2).trans
        (frame actual fields.1))

private theorem retained_store_fields (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    serverStoreH (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2 =
      serverStoreH before := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready
      (frontendPartH before.1.1.server) <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult, actual] <;> rfl

/-- Actual one-use retention keeps the whole record Server while committing its real control, consumed IDs and token roster. -/
theorem retain_server_store (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  (congrArg (fun point : RustM (Option Nat) × StateH n source P KemSK => serverStoreH point.2)
    (OracleComp.eq_of_mem_support_pure _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run] at supported))).trans
        (retained_store_fields ready before)

variable {E I : Type} {base : OracleSpec I} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

/-- Every genuine ordinary Server kernel query closes its full-store frame internally. -/
theorem server_kernel_store
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  rcases query with (request | request) | request <;> first
    | exact primitive_server_store cfg.setup cfg.checks cfg.representation cfg.created.seed request before result supported
    | exact kem_server_store cfg exposed (.inr request) before result supported
    | exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- Every ordinary Server agreement call keeps the complete store after its genuine request journal. -/
theorem server_old_store (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  exact supported.elim (fun middle fields =>
    (simulate_all_server_store _ (server_kernel_store cfg exposed) _ middle.2 result fields.2).trans
      (server_request_store query.1 before middle fields.1))

/-- Every actual observed Server driver query keeps the full store through its real root or ordinary branch. -/
theorem server_driver_store (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases query with
  | inl rootQuery =>
      exact (root_program_server_store cfg.setup.hmac index rootQuery
        (before.1, ((maskNativeH before.2.1.1, before.2.1.2), before.2.2)) result
        (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run cfg.setup cfg.checks
          cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index rootQuery before]
          at supported)).trans (server_store_mask before.2)
  | inr oldQuery =>
      exact observed_lift_server_store _ before result
        (fun actual member => server_old_store cfg exposed oldQuery before.2 actual member) supported

/-- Every actual authentication callback retains the complete Server store and the genuine shared-cache effects. -/
theorem authentication_server_store (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH cfg.setup.source.crypto source.verify query).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  cases query with
  | hash request =>
      exact map_server_store
        (worldWorkH (effectsH (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request)))))
        (fun digest => .Some (RegistrationAuthenticationShared.digestArray digest)) before result
        (fun actual member => world_server_store _ before actual
          (fun reached called => effects_server_store _ trivial before.1.1.server.world.world reached called) member)
        (by simpa only [authenticationCallbacksH, bind_pure_comp] using supported)
  | mldsa request => exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | ed25519 request => exact congrArg (fun point => serverStoreH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The complete original authentication controller and final mask retain the whole Server store on every result. -/
theorem authenticate_server_store (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before)) :
    serverStoreH result.2 = serverStoreH before :=
  finish_native_server_store
    (simulateQ (authenticationCallbacksH cfg.setup.source.crypto source.verify) (RegistrationAuthenticationExecutor.begin pin packet))
    before result
    (fun actual member => simulate_all_server_store _ (authentication_server_store cfg) _ before actual member) supported

/-- Every actual Current side callback keeps the full store through its original mask, counter, authentication and reservation effects. -/
theorem server_side_store
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH cfg.setup cfg.reserveRegistration query).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  cases query with
  | view | tick | pin =>
      simp only [serverSideH, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run, StateT.run_pure,
        pure_bind, map_pure] at supported
      exact congrArg (fun point : _ × (List (Option Handle) × StateH n source P KemSK) => serverStoreH point.2.2)
        (OracleComp.eq_of_mem_support_pure _ supported)
  | authenticate pin packet =>
      exact observed_lift_server_store _ before result
        (fun actual member => authenticate_server_store cfg pin packet before.2 actual member) supported
  | reserve =>
      exact observed_lift_server_store _ before result
        (fun actual member => platform_server_store cfg.reserveRegistration before.2 actual member) supported

/-- Every unchanged actual Current handler branch closes its full Server-store frame internally. -/
theorem accept_handler_server_store (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index query).run before)) :
    serverStoreH result.2.2 = serverStoreH before.2 := by
  rcases query with (query | ready) | query
  · exact server_driver_store cfg exposed index query before result supported
  · exact observed_lift_server_store _ before result
      (fun actual member => retain_server_store ready before.2 actual member) supported
  · exact server_side_store cfg query before result supported

/-- Complete actual typed Accept preserves the whole Server store, including failures, root observations and fresh token retention. -/
theorem accept_server_store (index : Nat) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet).run before)) :
    serverStoreH result.2 = serverStoreH before := by
  simp only [acceptH, runObservedH, acceptObservedH, StateT.run] at supported
  exact Exists.elim (OracleComp.mem_support_map_peel _ _ supported)
    (fun actual fields =>
      (congrArg (fun point : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK =>
        serverStoreH point.2) fields.2).trans
        (simulate_observed_server_store _ (accept_handler_server_store cfg exposed index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)
          ([], before) actual fields.1))

/-- Every interpretation of the same actual complete Accept preserves the full reached Server store, without a World certificate. -/
theorem accept_interpreted_server_store (index : Nat) (packet : registration.InitPacket)
    (cells : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run before))) :
    serverStoreH result.2 = serverStoreH before :=
  accept_server_store cfg exposed index packet before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_request_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_all_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_all_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_leaf_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_program_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.map_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.map_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authentication_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_server_store

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_server_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_server_store
