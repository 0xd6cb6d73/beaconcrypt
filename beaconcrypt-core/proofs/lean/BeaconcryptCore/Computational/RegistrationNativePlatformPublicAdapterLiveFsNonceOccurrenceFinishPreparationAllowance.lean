-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceFinishDriverAllowance

/-! Literal Finish preparation keeps every phase gate and pre-transition failure, performs its original terminal local phase update before authentication, and cannot increase physical sender allowance. Hash/authentication frames and actual rejection payment are supplied internally on the same supported result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconPreparation (Prepared)
open PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativeBeaconFrontend (Owner)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (direction : Direction) (ordinal : Nat)

private theorem finish_prepare_pure_allowance (value : A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((pure value : Component.InitialOpening.BeaconM n source P KemSK A) owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  change result ∈ support ((((pure value : Component.InitialOpening.BeaconM n source P KemSK A).run owners).run environment).run before) at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact Nat.le_refl _

private theorem finish_auth_hash_physical_frame (bytes : Pqxdh.Bytes) (before : State n source P KemSK)
    (result : CtxRomAuth.CtxDigest × State n source P KemSK)
    (supported : result ∈ support ((Component.World.maskedQueries (.inr (.hash bytes))).run before)) :
    physicalTables result.2 = physicalTables before := by
  simp only [Component.World.maskedQueries, Component.finishNative, StateT.run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  change actual ∈ support ((worldWork (effects (.inr (.hash bytes)))).run before) at entered
  exact physical_world_frame (effects (.inr (.hash bytes))) before (fun raw queried => by
    simp only [effects, capability, StateT.run, publicHash, bind_pure_comp, support_map] at queried
    obtain ⟨digest, _, rfl⟩ := queried
    rfl) actual entered

/-- Actual response authentication retains both physical tables through its hash or literal signature-check branch. -/
theorem finish_authentication_physical_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RegistrationAuthenticationExecutor.Spec.Range query × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.authentication setup query owners environment before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  cases query with
  | hash request =>
    simp only [Component.BeaconFinish.authentication, support_map] at supported
    obtain ⟨actual, entered, rfl⟩ := supported
    exact finish_auth_hash_physical_frame _ before.2 actual entered
  | mldsa request =>
    change result ∈ support ((((Component.BeaconFinish.authentication setup (.mldsa request)).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.authentication, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | ed25519 request =>
    change result ∈ support ((((Component.BeaconFinish.authentication setup (.ed25519 request)).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.authentication, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl

/-- Every adaptive authentication program retains that same physical frame, with all checks and reached observations intact. -/
theorem finish_authentication_program_physical_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ (Component.BeaconFinish.authentication setup) work).run owners).run environment).run before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    rfl
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    exact (ih actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
      (finish_authentication_physical_frame setup query owners environment before actual queried)

/-- The actual terminal local phase update precedes authentication and preserves both physical tables. -/
theorem finish_prepare_authentication_physical_frame (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted)
    (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareAuthentication setup index pending aborted packet owners environment before)) :
    physicalTables result.2.2 = physicalTables before.2 := by
  have phaseRun :
      (Component.BeaconFinish.phaseBase (n := n) (source := source) (P := P) (KemSK := KemSK)
        index (.aborted aborted)).run owners =
      pure ((), match owners[index]? with
        | none => owners
        | some owner => owners.set index {owner with phase := .aborted aborted}) := rfl
  change result ∈ support ((((Component.BeaconFinish.prepareAuthentication setup index pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareAuthentication, StateT.run_bind, phaseRun, pure_bind] at supported
  exact finish_authentication_program_physical_frame setup _ _ _ _ result supported

private theorem finish_prepare_choice_allowance {index : Nat} (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareChoice index owner scalar reply owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  cases reply with
  | fail error =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.fail error)).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, entered, rfl⟩ := supported
    exact finish_rejected_allowance direction ordinal owner _ owners environment before actual entered
  | div =>
    change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar .div).run owners).run environment).run before) at supported
    simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
    obtain ⟨actual, entered, rfl⟩ := supported
    exact finish_rejected_allowance direction ordinal owner _ owners environment before actual entered
  | ok outcome => cases outcome with
    | Err failure =>
      cases failure with
      | Rejected rejected =>
        change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.ok (.Err (.Rejected rejected)))).run owners).run environment).run before) at supported
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, entered, rfl⟩ := supported
        rw [Component.BeaconFinish.restored_base_run, support_pure, Set.mem_singleton_iff] at entered
        subst actual
        exact Nat.le_refl _
      | Aborted abortedFailure =>
        change result ∈ support ((((Component.BeaconFinish.prepareChoice index owner scalar (.ok (.Err (.Aborted abortedFailure)))).run owners).run environment).run before) at supported
        simp only [Component.BeaconFinish.prepareChoice, StateT.run_map, support_map] at supported
        obtain ⟨actual, entered, rfl⟩ := supported
        exact finish_rejected_allowance direction ordinal owner _ owners environment before actual entered
    | Ok authenticated => exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported

/-- The actual authentication-result continuation cannot increase physical sender allowance, including rejection. -/
theorem finish_prepare_active_allowance (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  change result ∈ support ((((Component.BeaconFinish.prepareActive setup index owner scalar pending aborted packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepareActive, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, entered, continued⟩ := supported
  have frame := finish_prepare_authentication_physical_frame setup index pending aborted packet owners environment before actual entered
  have same := record_allowance_frame direction ordinal before.2.1.1.server.world.world actual.2.2.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have paid := finish_prepare_choice_allowance direction ordinal owner scalar actual.1.1.1
    actual.1.1.2 actual.1.2 actual.2 result continued
  rw [same] at paid
  exact paid

/-- Every literal Finish preparation branch pays internally, including all inactive phases and pre-transition fail/div. -/
theorem finish_prepare_allowance (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((Prepared source × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.prepare setup index packet owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  change result ∈ support ((((Component.BeaconFinish.prepare setup index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.prepare, StateT.run_bind, StateT.run_get, pure_bind] at supported
  cases found : owners[index]? with
  | none =>
    simp only [found] at supported
    exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
  | some owner =>
    cases phase : owner.phase with
    | fresh =>
      simp only [found, phase] at supported
      exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
    | freshWithCoins scalar =>
      simp only [found, phase] at supported
      exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
    | established completed =>
      simp only [found, phase] at supported
      exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
    | aborted control =>
      simp only [found, phase] at supported
      exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
    | initSent pending scalar =>
      cases aborted : pending.aborted_state with
      | fail error =>
        simp only [found, phase, aborted] at supported
        exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
      | div =>
        simp only [found, phase, aborted] at supported
        exact finish_prepare_pure_allowance direction ordinal _ owners environment before result supported
      | ok control =>
        simp only [found, phase, aborted] at supported
        exact finish_prepare_active_allowance direction ordinal setup index owner scalar pending control packet owners environment before result supported

/-- The locally derived role allowance is zero for Server sends and at most one for Beacon sends. -/
def beaconDirectionCredit (direction : Direction) : Nat := if direction = .beaconToServer then 1 else 0

/-- Actual post credit is bounded by the original role, even on arbitrary entering root tables and failures. -/
theorem beacon_post_credit_le (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (before : State n source P KemSK) : beaconPostCredit direction ready before ≤ beaconDirectionCredit direction := by
  cases direction <;> cases ready with
  | fail error => exact Nat.zero_le _
  | div => exact Nat.zero_le _
  | ok outcome => cases outcome with
    | none => exact Nat.zero_le _
    | some value =>
      cases found : before.1.1.roots value.reference <;>
        simp only [beaconPostCredit, found, birthRoleCredit, beaconDirectionCredit, ite_true, ite_false, reduceCtorEq, Nat.le_refl, Nat.zero_le]

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

private theorem finish_agreement_actual_run (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse) :
    simulateQ (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated)) =
      (do let outcome ← simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex)
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
          Component.BeaconFinish.post setup.source index owner
            (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.completion outcome) :
        Component.InitialOpening.BeaconM n source P KemSK (RustM (Option Pqxdh.Bytes))) := by
  let actual : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.Spec
      (Component.InitialOpening.BeaconM n source P KemSK) := fun query => match query with
    | .inl query => Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex query
    | .inr ready => Component.BeaconFinish.post setup.source index owner ready
  have callbacks :
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet ∘ₛ
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar) = actual := by
    funext query
    dsimp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift]
    erw [simulateQ_spec_query]
    cases query <;> rfl
  rw [← QueryImpl.simulateQ_compose, callbacks]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client,
    simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.finish, simulateQ_spec_query]
  have driverCallbacks :
      (actual ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift) =
      Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner scalar rootIndex := by
    funext query
    simp [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.driverLift, actual]
  rw [← QueryImpl.simulateQ_compose, driverCallbacks]

/-- The SAME actual post-authentication client joins real agreement and its resulting post/install allowance internally. -/
theorem finish_agreement_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owner : Owner source) (scalar : PqxdhJointGapDh.ScalarBytes) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((((simulateQ
      (Component.BeaconFinish.finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.agreementLift owner scalar)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconClient.client authenticated))).run owners).run environment).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconDirectionCredit direction := by
  rw [finish_agreement_actual_run] at supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, entered, continued⟩ := supported
  have frame := finish_driver_program_physical_frame setup selected pairs publicKey challenge exposed owner scalar rootIndex
    _ owners environment before actual entered
  have same := record_allowance_frame direction ordinal before.2.1.1.server.world.world actual.2.2.1.1.server.world.world
    (congrArg Prod.fst frame) (congrArg Prod.snd frame)
  have paid := finish_post_allowance setup.source direction ordinal index owner _ actual.1.1.2 actual.1.2 actual.2 result continued
  rw [same] at paid
  exact paid.trans (Nat.add_le_add_left (beacon_post_credit_le direction _ actual.2.2) _)

/-- One complete literal Finish body pays its internally derived local role allowance; total lifetime credit is a separate internal join. -/
theorem finish_body_role_allowance (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support (Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet owners environment before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world + beaconDirectionCredit direction := by
  change result ∈ support ((((Component.BeaconFinish.body setup selected pairs publicKey challenge exposed rootIndex index packet).run owners).run environment).run before) at supported
  simp only [Component.BeaconFinish.body, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, entered, continued⟩ := supported
  have paid := finish_prepare_allowance direction ordinal setup index packet owners environment before actual entered
  cases prepared : actual.1.1.1 with
  | finished reply =>
    simp only [prepared, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact paid.trans (Nat.le_add_right _ _)
  | authenticated owner scalar authenticated =>
    simp only [prepared] at continued
    exact (finish_agreement_allowance direction ordinal setup selected pairs publicKey challenge exposed rootIndex index packet
      owner scalar authenticated actual.1.1.2 actual.1.2 actual.2 result continued).trans (Nat.add_le_add_right paid _)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_program_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_program_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authentication_physical_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authentication_physical_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_active_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_active_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconDirectionCredit' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconDirectionCredit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_post_credit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_post_credit_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_allowance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_role_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_role_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_world_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_program_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_authentication_physical_frame includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_authentication_program_physical_frame]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_active_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_rejected_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_active_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beaconDirectionCredit excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.beacon_post_credit_le excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_agreement_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_post_allowance]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_body_role_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_prepare_allowance]
