-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlPhysicalBundle
/-! Actual Server agreement callbacks retain the whole physical owner roster through the same ordinary, provider, root-reference and observation states. These are complete support frames; no physical readiness, source invariant or success promise is supplied by a caller. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}

private theorem provider_roster {A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((providerWorkH work).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [providerWorkH, StateT.run, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

private theorem kem_roster
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((kemProviderH setup selected pairs publicKey challenge exposed query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  unfold kemProviderH at supported
  split at supported
  · split at supported <;> exact provider_roster _ before result supported
  · exact provider_roster _ before result supported

private theorem simulate_roster {J A : Type} {spec : OracleSpec J}
    (impl : QueryImpl spec (HM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (frame : ∀ query before actual, actual ∈ support ((impl query).run before) →
      physicalRosterH actual.2 = physicalRosterH before)
    (work : OracleComp spec A) (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((simulateQ impl work).run before)) :
    physicalRosterH result.2 = physicalRosterH before :=
  OracleComp.simulateQ_run_preserves_inv_of_query impl
    (fun state => physicalRosterH state = physicalRosterH before)
    (fun query state prior actual member => (frame query state actual member).trans prior)
    work before rfl result supported

private theorem observed_roster {A : Type}
    (work : HM (n := n) (source := source) (P := P) (KemSK := KemSK) A)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : A × (List (Option Handle) × StateH n source P KemSK))
    (frame : ∀ actual ∈ support (work.run before.2), physicalRosterH actual.2 = physicalRosterH before.2)
    (supported : result ∈ support ((liftObservedH work).run before)) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2.2) same).trans (frame actual called)

private theorem root_leaf_roster (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (request : agreement.RootKdfRequest) (word : RegistrationNativeSecretWord.Word)
    (before : StateH n source P KemSK) (result : Option Handle × StateH n source P KemSK)
    (supported : result ∈ support ((rootLeafH hmac index request word).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_admitted hmac index request word before admitted] at supported
    obtain ⟨actual, _called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    exact (congrArg (fun point => physicalRosterH point.2) same).trans rfl
  · rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.leaf_refused hmac index request word before admitted] at supported
    exact congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

private theorem root_program_roster (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : Bool × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((rootProgramH hmac index query).run before)) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  simp only [rootProgramH, StateT.run, mem_support_bind_iff] at supported
  obtain ⟨actual, called, finished⟩ := supported
  exact (congrArg (fun point => physicalRosterH point.2.2)
    (OracleComp.eq_of_mem_support_pure _ finished)).trans
      (root_leaf_roster hmac index _ query.2 before.2 actual called)

/-- Every ordinary classical backend reply retains the whole physical roster while keeping its actual auxiliary state and original native mask. -/
theorem server_primitive_physical_roster
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (seed : PqxdhJointIdentity.IdentitySeed)
    (query : RegistrationNativeKemInterface.OtherSpec.Domain) (before : StateH n source P KemSK)
    (result : RegistrationNativeKemInterface.OtherSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((primitiveOtherH setup checks representation seed query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [primitiveOtherH, finishNativeH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

variable {E : Type} [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (exposed : Bool)

/-- Every actual Server primitive internally closes its physical-roster frame, preserving all real KEM/provider changes. -/
theorem server_kernel_physical_roster
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : StateH n source P KemSK)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverKernelH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | inl query =>
    cases query with
    | inl primitive => exact server_primitive_physical_roster cfg.setup cfg.checks cfg.representation cfg.created.seed primitive before result supported
    | inr kem => exact kem_roster cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed (.inr kem) before result supported
  | inr request => exact congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The actual Server request journal and its complete ordinary program preserve the physical roster through the same reached states. -/
theorem server_old_physical_roster
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((serverOldH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [serverOldH, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  have journal : physicalRosterH actual.2 = physicalRosterH before :=
    congrArg (fun point : Unit × StateH n source P KemSK => physicalRosterH point.2)
      (OracleComp.eq_of_mem_support_pure _ (by simpa only [server_journal_run] using called))
  exact (simulate_roster _ (server_kernel_physical_roster cfg exposed) _ actual.2 result continued).trans journal

/-- Every actual observed Server driver query retains the whole physical roster through its unchanged root or ordinary branch. -/
theorem server_driver_physical_roster (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index query).run before)) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  cases query with
  | inl rootQuery =>
    rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.server_driver_root_run cfg.setup cfg.checks cfg.representation cfg.created.seed
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed index rootQuery before] at supported
    exact (root_program_roster cfg.setup.hmac index rootQuery _ result supported).trans (physical_roster_mask before.2)
  | inr oldQuery =>
    exact observed_roster _ before result
      (fun actual member => server_old_physical_roster cfg exposed oldQuery before.2 actual member) supported

/-- Every adaptive actual Server driver preserves the physical roster under any same interpreter without freezing its other reached effects. -/
theorem server_driver_program_physical_roster {A : Type}
    (cells : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
    (index : Nat) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : A × (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ cells
      ((simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
        cfg.challenge exposed index) work).run before))) :
    physicalRosterH result.2.2 = physicalRosterH before.2 :=
  OracleComp.simulateQ_run_preserves_inv_of_query _
    (fun state => physicalRosterH state.2 = physicalRosterH before.2)
    (fun query state prior actual member => (server_driver_physical_roster cfg exposed index query state actual member).trans prior)
    work before rfl result (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)


private theorem authentication_roster (query : RegistrationAuthenticationExecutor.Spec.Domain)
    (before : StateH n source P KemSK)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((authenticationCallbacksH cfg.setup.source.crypto source.verify query).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  cases query with
  | hash request =>
    simp only [authenticationCallbacksH, bind_pure_comp, StateT.run_map] at supported
    obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
    have frame : physicalRosterH actual.2 = physicalRosterH before := by
      simp only [worldWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at called
      obtain ⟨leaf, member, rfl⟩ := called
      simp only [effectsH, capabilityH, StateT.run, bind_pure_comp, sampledH,
        Functor.map_map, support_map] at member
      obtain ⟨sampled, _drawn, rfl⟩ := member
      rfl
    exact (congrArg (fun point => physicalRosterH point.2) same).trans frame
  | mldsa request => exact congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)
  | ed25519 request => exact congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)

/-- The unchanged authentication program and its original final mask retain the entire physical roster through every verification and shared-cache outcome. -/
theorem authenticate_physical_roster (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : StateH n source P KemSK)
    (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × StateH n source P KemSK)
    (supported : result ∈ support ((authenticateH cfg.setup.source.crypto source.verify pin packet).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [authenticateH, finishNativeH, StateT.run, support_map] at supported
  obtain ⟨actual, called, rfl⟩ := supported
  exact (physical_roster_mask actual.2).trans
    (simulate_roster _ (authentication_roster cfg) _ before actual called)

omit [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations] in
private theorem retained_roster (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) :
    physicalRosterH (RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult ready before).2 = physicalRosterH before := by
  cases actual : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retain ready (frontendPartH before.1.1.server) <;>
    simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retainedResult, actual] <;> rfl

omit [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations] in
/-- Actual one-use retention preserves the physical roster while retaining its real consumed-ID, control and token changes at the reached state. -/
theorem retain_physical_roster (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : StateH n source P KemSK) (result : RustM (Option Nat) × StateH n source P KemSK)
    (supported : result ∈ support ((retainReferenceH ready).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.retain_reference_run] at supported
  exact (congrArg (fun point => physicalRosterH point.2) (OracleComp.eq_of_mem_support_pure _ supported)).trans
    (retained_roster ready before)

omit [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations] in
private theorem platform_roster {A : Type} (work : StateT P ProbComp A)
    (before : StateH n source P KemSK) (result : A × StateH n source P KemSK)
    (supported : result ∈ support ((platformWorkH work).run before)) :
    physicalRosterH result.2 = physicalRosterH before := by
  simp only [platformWorkH, nativeWorkH, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨actual, _called, rfl⟩ := supported
  rfl

/-- Every actual Current side query preserves the physical roster through the same view, counter, pin, authentication or platform-reservation result. -/
theorem server_side_physical_roster
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((serverSideH cfg.setup cfg.reserveRegistration query).run before)) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  cases query with
  | view | tick | pin =>
    simp only [serverSideH, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
      StateT.run_bind, RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
      RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run, StateT.run_pure,
      pure_bind, map_pure] at supported
    exact congrArg (fun point : _ × (List (Option Handle) × StateH n source P KemSK) => physicalRosterH point.2.2)
      (OracleComp.eq_of_mem_support_pure _ supported)
  | authenticate pin packet =>
    exact observed_roster _ before result
      (fun actual member => authenticate_physical_roster cfg pin packet before.2 actual member) supported
  | reserve =>
    exact observed_roster _ before result
      (fun actual member => platform_roster cfg.reserveRegistration before.2 actual member) supported

/-- Every unchanged actual Accept handler closes its physical-roster frame internally, retaining root observations and real one-use retention. -/
theorem accept_handler_physical_roster (index : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Domain)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec.Range query ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
      cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index query).run before)) :
    physicalRosterH result.2.2 = physicalRosterH before.2 := by
  rcases query with (query | ready) | query
  · exact server_driver_physical_roster cfg exposed index query before result supported
  · exact observed_roster _ before result
      (fun actual member => retain_physical_roster ready before.2 actual member) supported
  · exact server_side_physical_roster cfg query before result supported

/-- Actual complete typed Accept preserves the whole physical roster under every same cell interpretation and every genuine outcome, without a caller frame or success certificate. -/
theorem accept_physical_roster (index : Nat) (packet : registration.InitPacket)
    (cells : QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + unifSpec) ProbComp)
    (before : StateH n source P KemSK)
    (result : (RustM (Option Nat) × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells
      ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge
        exposed cfg.reserveRegistration index packet).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported
  simp only [acceptH, runObservedH, acceptObservedH, StateT.run] at original
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ original
  have frame := OracleComp.simulateQ_run_preserves_inv_of_query
    (acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      exposed cfg.reserveRegistration index)
    (fun state => physicalRosterH state.2 = physicalRosterH before)
    (fun query state prior reached member => (accept_handler_physical_roster cfg exposed index query state reached member).trans prior)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet) ([], before) rfl actual called
  exact (congrArg (fun point => physicalRosterH point.2) same).trans frame

set_option backward.isDefEq.respectTransparency false in
/-- The original successfully parsed raw Accept preserves that same complete physical roster and all root observations; the parser equation is a local same-packet boundary. -/
theorem raw_accept_physical_roster (index parsed : Nat) (raw : Slice U8) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) = some packet)
    (cells : QueryImpl CellSpec ProbComp) (before : StateH n source P KemSK)
    (result : (Option Nat × List (Option Handle)) × StateH n source P KemSK)
    (supported : result ∈ support (simulateQ cells ((lowH cfg index parsed (.inl (.inr (.accept raw)))).run before))) :
    physicalRosterH result.2 = physicalRosterH before := by
  rw [raw_accept_run cfg index parsed raw packet decoded, simulateQ_map] at supported
  obtain ⟨actual, called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact (congrArg (fun point => physicalRosterH point.2) same).trans
    (accept_physical_roster cfg _ index packet cells before actual called)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_primitive_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_primitive_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_kernel_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_old_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_program_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_driver_program_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.authenticate_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.retain_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.server_side_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_handler_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.accept_physical_roster
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_physical_roster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.raw_accept_physical_roster
