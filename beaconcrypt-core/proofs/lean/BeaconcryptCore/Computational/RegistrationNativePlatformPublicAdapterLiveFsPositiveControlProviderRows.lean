-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconKem
/-! Actual nonconstructor KEM operations keep the private generated-key rows while retaining their genuine transcript and getter-phase changes. The ordinary Server callbacks below derive this narrower frame from their original query syntax. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The exact private generated-key rows, separately from transcript and saved getter phase. -/
def keyRowsH (before : StateH n source P KemSK) : List (MlKem768PublicKey × KemSK) :=
  (providerView before).1.keys

private theorem provider_work_rows {Value : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before.1.2.1), actual.2.1.keys = before.1.2.1.1.keys)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    keyRowsH result.2 = keyRowsH before := by
  simp only [providerWorkH, StateT.run, support_map] at supported
  obtain ⟨actual, member, rfl⟩ := supported
  exact frame actual (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ member)

variable {I : Type} {base : OracleSpec I}

/-- Every actual H noncreation KEM query retains exactly its private rows, including all refusal, selected-getter and ordinary unexposed sampling branches. -/
theorem kem_key_rows
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
    (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (quiet : ¬RegistrationNativeSecretWordKemEarlyKeys.Creates (KemSK := KemSK) query)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    keyRowsH result.2 = keyRowsH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported
    · exact provider_work_rows _ before result
        (fun actual member => RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem
          selected pairs publicKey challenge _ quiet before.1.2.1 actual member) supported
    · apply provider_work_rows _ before result _ supported
      intro actual member
      simp only [StateT.run_lift, bind_pure_comp, support_map] at member
      obtain ⟨reply, _sampled, rfl⟩ := member
      rfl
  · exact provider_work_rows _ before result
      (fun actual member => RegistrationNativeSecretWordKemEarlyKeys.noncreate_keys setup.baseImpl setup.kem
        selected pairs publicKey challenge _ quiet before.1.2.1 actual member) supported


private theorem mapped_key_rows {A Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A) (finish : A → Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (frame : ∀ actual ∈ support (work.run before), actual.2.1.2.1.1.keys = before.1.2.1.1.keys)
    (supported : result ∈ support ((finish <$> work).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  rw [StateT.run_map] at supported
  obtain ⟨actual, member, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact frame actual member

section PrimitiveRuntime
variable {E : Type} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Server primitive AST never creates a private KEM row; all conversion, root, refusal and encapsulation outcomes keep the exact existing key list. -/
theorem server_primitive_key_rows
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server cfg.checks query)).run before)) :
    result.2.1.2.1.1.keys = before.1.2.1.1.keys := by
  rcases query with ⟨query, word⟩
  cases query with
  | convertPublic key =>
      exact congrArg (fun provider => provider.1.keys)
        (primitive_provider_view cfg.setup cfg.checks cfg.representation cfg.created.seed (.convertPublic key) before result
          (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
            serverKernelH] using supported))
  | convertSecret role =>
      exact congrArg (fun provider => provider.1.keys)
        (primitive_provider_view cfg.setup cfg.checks cfg.representation cfg.created.seed (.convertSecret role) before result
          (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
            serverKernelH] using supported))
  | generate role =>
      exact congrArg (fun provider => provider.1.keys)
        (primitive_provider_view cfg.setup cfg.checks cfg.representation cfg.created.seed (.generate role) before result
          (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
            serverKernelH] using supported))
  | dh request =>
      exact congrArg (fun provider => provider.1.keys)
        (primitive_provider_view cfg.setup cfg.checks cfg.representation cfg.created.seed (.dh request) before result
          (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.other, simulateQ_spec_query,
            serverKernelH] using supported))
  | root request | decapsulate ciphertext =>
      exact congrArg (fun point : _ × StateH n source P KemSK => point.2.1.2.1.1.keys)
        (OracleComp.eq_of_mem_support_pure _
          (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
            simulateQ_spec_query, serverKernelH, StateT.run_pure, simulateQ_pure] using supported))
  | encapsulate key =>
      cases key with
      | none =>
          exact congrArg (fun point : _ × StateH n source P KemSK => point.2.1.2.1.1.keys)
            (OracleComp.eq_of_mem_support_pure _
              (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server,
                simulateQ_pure, StateT.run_pure] using supported))
      | some key =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at supported
          split at supported
          · exact mapped_key_rows _ _ before result
              (fun actual member => kem_key_rows cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
                (.inr (.inr (RegistrationRootInput.pqKey key))) (by intro impossible; exact impossible)
                before actual member)
              (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate,
                simulateQ_map, simulateQ_spec_query, serverKernelH] using supported)
          · exact congrArg (fun point : _ × StateH n source P KemSK => point.2.1.2.1.1.keys)
              (OracleComp.eq_of_mem_support_pure _
                (by simpa only [simulateQ_pure, StateT.run_pure] using supported))

end PrimitiveRuntime

/-- Lifting actual H work retains its key-row result and full observation carrier, with a local frame used only for composition. -/
theorem observed_lift_key_rows {Value : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Value × (List (Option CellService.Handle) × StateH n source P KemSK))
    (frame : ∀ actual ∈ support (work.run before.2), keyRowsH actual.2 = keyRowsH before.2)
    (supported : result ∈ support ((liftObservedH work).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run work before] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point : Value × (List (Option CellService.Handle) × StateH n source P KemSK) =>
    keyRowsH point.2.2) same).trans (frame actual member)

/-- Exact query frames lift through the unchanged adaptive program with all reached state retained. -/
theorem simulate_observed_key_rows {J Value : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (OM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      keyRowsH actual.2.2 = keyRowsH before.2)
    (work : OracleComp spec Value) (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Value × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => keyRowsH state.2 = keyRowsH before.2)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

private theorem root_leaf_key_rows (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option CellService.Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    keyRowsH result.2 = keyRowsH before :=
  if admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then
    Exists.elim (OracleComp.mem_support_map_peel _ _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted] at supported))
      (fun actual fields =>
        (congrArg (fun point : Option CellService.Handle × StateH n source P KemSK => keyRowsH point.2) fields.2).trans rfl)
  else
    congrArg (fun point : Option CellService.Handle × StateH n source P KemSK => keyRowsH point.2)
      (OracleComp.eq_of_mem_support_pure _
        (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted] at supported))

private theorem root_program_key_rows (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index query).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff] at supported
  exact supported.elim (fun actual fields =>
    (congrArg (fun point : Bool × (List (Option CellService.Handle) × StateH n source P KemSK) => keyRowsH point.2.2)
      (OracleComp.eq_of_mem_support_pure _ fields.2)).trans
        (root_leaf_key_rows hmac index _ query.2 before.2 actual fields.1))

private theorem server_request_key_rows (request : RegistrationAgreementExecutor.Request)
    (before : StateH n source P KemSK) (result : Unit × StateH n source P KemSK)
    (supported : result ∈ support ((serverRequestH request).run before)) :
    keyRowsH result.2 = keyRowsH before :=
  congrArg (fun point : Unit × StateH n source P KemSK => keyRowsH point.2)
    (OracleComp.eq_of_mem_support_pure _ (by simpa only [server_journal_run] using supported))

section DriverRuntime
variable {E : Type} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

private theorem server_old_key_rows
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    keyRowsH result.2 = keyRowsH before := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, journal, called⟩ := supported
  exact (server_primitive_key_rows cfg exposed query middle.2 result called).trans
    (server_request_key_rows query.1 before middle journal)

/-- Every actual root-reference driver query preserves the generated private key list, while its journal, getter phase, transcript, observations and root state retain their original effects. -/
theorem server_driver_key_rows (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  rcases query with rootQuery | oldQuery
  · simp only [serverDriverH, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, journal, called⟩ := supported
    exact (root_program_key_rows cfg.setup.hmac index rootQuery middle.2 result called).trans
      (observed_lift_key_rows _ before middle
        (fun actual member => server_request_key_rows _ before.2 actual member) journal)
  · exact observed_lift_key_rows _ before result
      (fun actual member => server_old_key_rows cfg exposed oldQuery before.2 actual member)
      (by simpa only [serverDriverH] using supported)

end DriverRuntime

private theorem retained_key_rows (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    keyRowsH (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2 = keyRowsH before := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready
      (frontendPartH before.1.1.server) <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult, actual] <;> rfl

private theorem retain_key_rows (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before)) :
    keyRowsH result.2 = keyRowsH before :=
  (congrArg (fun point : RustM (Option Nat) × StateH n source P KemSK => keyRowsH point.2)
    (OracleComp.eq_of_mem_support_pure _
      (by rwa [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run] at supported))).trans
        (retained_key_rows ready before)

section AcceptRuntime
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {E : Type} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

private theorem server_side_key_rows
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH cfg.setup cfg.reserveRegistration query).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  cases query with
  | view | tick | pin =>
      simp only [serverSideH, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run, StateT.run_pure,
        pure_bind, map_pure] at supported
      exact congrArg (fun point : _ × (List (Option CellService.Handle) × StateH n source P KemSK) => keyRowsH point.2.2)
        (OracleComp.eq_of_mem_support_pure _ supported)
  | authenticate pin packet =>
      exact observed_lift_key_rows _ before result
        (fun actual member => congrArg (fun provider => provider.1.keys)
          (authentication_provider_view cfg.setup.source.crypto source.verify pin packet before.2 actual member)) supported
  | reserve =>
      exact observed_lift_key_rows _ before result
        (fun actual member => congrArg (fun provider => provider.1.keys)
          (native_provider_view _ before.2 actual member)) supported

private theorem accept_handler_key_rows (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index query).run before)) :
    keyRowsH result.2.2 = keyRowsH before.2 := by
  rcases query with (query | ready) | query
  · exact server_driver_key_rows cfg exposed index query before result supported
  · exact observed_lift_key_rows _ before result
      (fun actual member => retain_key_rows ready before.2 actual member) supported
  · exact server_side_key_rows cfg query before result supported

/-- Complete actual Accept retains the exact generated private key rows on every outcome; real getter phase, transcript, root, observations and frontend effects remain unchanged computations. -/
theorem accept_key_rows (index : Nat) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : result ∈ support ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index packet).run before)) :
    keyRowsH result.2 = keyRowsH before := by
  simp only [acceptH, runObservedH, acceptObservedH, StateT.run] at supported
  obtain ⟨actual, member, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point : (RustM (Option Nat) × List (Option CellService.Handle)) × StateH n source P KemSK =>
    keyRowsH point.2) same).trans
    (simulate_observed_key_rows _ (accept_handler_key_rows cfg exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)
      ([], before) actual member)

/-- Every fixed cell/coin interpreter retains the same actual Accept private rows, with no invariant, source or whole-method certificate. -/
theorem accept_interpreted_key_rows (index : Nat) (packet : registration.InitPacket)
    (cells : QueryImpl (CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option CellService.Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed cfg.reserveRegistration index packet).run before))) :
    keyRowsH result.2 = keyRowsH before :=
  accept_key_rows cfg exposed index packet before result
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)

end AcceptRuntime

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.keyRowsH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.keyRowsH
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_primitive_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_primitive_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.observed_lift_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.simulate_observed_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_key_rows
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_key_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_interpreted_key_rows
